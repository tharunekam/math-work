# Checkpoint 9: a fifth checked Lean helper and structural restrictions

## Completion status

**The original JSP-000899 / Erdos1082.erdos_1082.parts.i target remains unsolved.** This checkpoint contains proved partial statements, their reviews, and exact certificates. There is no original-target Lean checker pass, prize registration, solution PR, upstream merge, or award. A smallest hypothetical counterexample still has configurations not covered by these restrictions.

## Fifth authentic Lean check

[HankelPatterns.lean](lean/HankelPatterns.lean), SHA-256 `bd6390cf7dfcf32879d9fd61e4ae605d6a0cc4d929917bdb82f2e7c8ff74b84b`, proves that nine distinct real planar sites cannot have the stated nested equal-distance identities. Its explicit difference matrix factors through six coordinates, so its rank is at most six. The identities make it triangular with seven nonzero diagonal entries, forcing rank seven. The final corollary excludes distance patterns in which equal ordinary index sums always give equal distances.

The [checker receipt](lean/hankel-checker-receipt.json), SHA-256 `2a545b8f6aa75dadd84f957fe5bdd262bb423144b0894830bdaf996163952cf1`, records a real Lean 4.33.1 exit-zero run with warnings as errors and three declarations using only propext, Classical.choice and Quot.sound. It includes pinned Formal Conjectures and mathlib revisions, the exact command, library paths, source/checker hashes, timing and complete output. The [independent semantics review](lean/hankel-review.md) checked the indices, factorization, injectivity and the actual theorem statements. This makes five checked helper files across the run, including the previous 203-pattern geometric exclusion.

The [ordinary eight-site sharpening](theory/ordered-distance-sharpening.md) uses an odd skew-tridiagonal matrix and the strict sign of its kernel. That stronger result is reviewed ordinary mathematics, not an additional Lean pass. Neither theorem proves that arbitrary low-distance sets contain the prohibited ordered pattern.

## Analytic odd diameter-cycle rigidity

The [main proof](odd_diameter_rigidity/proof.md) and [thirteen-site supplement](odd_diameter_rigidity/from_thirteen.md) prove: for every odd m=2h+1 at least thirteen, a diameter cycle on all m sites using at most h+1 distances is a regular polygon. The argument uses strictly increasing chord chains, the squared displacement of four consecutive diameter edges, separation of six local turn types, and propagation of the larger-radius positions in the remaining period-three case. It needs no finite word search.

Both [independent reviews](odd_diameter_rigidity/from_thirteen_independent_review.md) and the [separate geometric audit](theory/odd-diameter-independent-review.md) passed. The [root review](odd_diameter_rigidity/root_review.md) records the two harmless post-review bibliographic changes and checks the all-orders odd-polygon extension prerequisite. Thus, in the existing sixteen- and seventeen-site no-three-collinear proof, the earlier computation over 8,190 binary words is an independent backup rather than a necessary dependency. The published completeness of the 228 ten-site patterns and their exact exclusions remain necessary; that entire finite theorem is not yet formalized in Lean.

Combining with the already saved [odd-polygon extension lemma](eisenstein/odd_polygon_extension.md), a 2d+2-site configuration with d distances, d at least seven, cannot have a bare diameter cycle on 2d-1 sites. Configurations with shorter cycles remain unresolved.

## Necessary conditions on a smallest counterexample

Write its cardinality as n=2s+2, with exactly s distances and s at least eight.

- **Color covers and spanning trees.** Every nonempty collection of q distance colors has vertex-cover number and graphic rank at least 2q+1. Every prescribed edge belongs to a spanning tree using its color three times and every other color twice. The proof applies the hereditary half-distance bound and Rado's independent-transversal theorem. See [proof](color_cover_induction/proof.md) and [independent review](theory/color-cover-independent-review.md).
- **High connectivity after deleting large colors.** Deleting the two largest distance classes leaves vertex connectivity at least floor((s-5)/3)+1. More generally the stated bound holds for two colors among the largest L with 6(L-1)<s-t and 3t<=s-5 after deleting any t sites. The proof combines cut geometry, a real inverse difference-set lemma derived from Lev–Smeliansky, and strict convexity of an arcsine matching curve. The [complete inequalities](color_cover_induction/linear_connectivity.md) and [independent review](theory/hereditary-extensions-independent-review.md) retain the exact hypotheses. At n=18 this gives connectivity after any one further vertex removal.
- **Convex layers.** For positive k, the first k full convex-hull layers contain at least 4k+1 sites if at least two sites remain. Moving both endpoints outward gives 2k strictly larger pair distances; otherwise the remainder would be a smaller counterexample. See [proof](color_cover_induction/convex_layers.md) and the root review.
- **Direction field.** When a noncollinear n-site complex configuration has fewer than (n+3)/2 distances, the field generated over the rationals by ratios of oriented equal-length segments equals the field generated by all normalized site coordinates. Deleting any two edge-indexed generator comparisons preserves that conclusion for a putative strict counterexample. The [proof](multiplicative_rank/direction_field.md) uses the primary finite-field direction theorem with a fully stated characteristic-zero transfer. The same lemma controls complex color-proportional difference maps; it does not prove real infinitesimal rigidity. The [origin stress test](multiplicative_rank/origin_stress_tests.md) explains why this field identity alone supplies no bounded multiplicative rank.

These are simultaneous necessary conditions, not sufficient conditions and not an exhaustive classification.

## A compatibility barrier worth preserving

An exact eight-color labeling of eighteen sites satisfies every hereditary color bound. Each of its 3,060 four-site equality patterns separately has a noncollinear planar realization. Those realizations use incompatible numeric distances. With one shared squared length per color, 120 exact four-site Gram equations have full coefficient rank on the 120 cubic monomials, forcing all squared lengths to zero. Thus it has no actual realization. The [manuscript](theory/hereditary-four-site.md), [verifier](theory/hereditary_four_site.py) and [receipt](theory/hereditary_four_site.json) preserve the shared-palette obstruction and distinguish it from checking isolated four-site patterns.

The active research continues on a global Euclidean implication of these restrictions. No publisher-ready handoff is created. The owned research branch remains the durable source of progress and authentic checker evidence.
