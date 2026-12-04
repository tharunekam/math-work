# Erdős 104: canonical prerequisites and the remaining gap

Audit for worker **w15**, 2026-12-04. This is a read-only prior-work map, not a proof or a new checker receipt. The exact full-root claim is `Erdos104.erdos_104`, recorded by math-work commit `2f785fb4fbfdfb57e8ae3b3dfa6bc857940d5070`. Existing descendants and their owners remain reserved.

## Sources and verification scope

- Canonical open-math-agents snapshot: [`618a8ba165fb9d0097808c5bf546444d1790f289`](https://github.com/lefttosolve2/open-math-agents/tree/618a8ba165fb9d0097808c5bf546444d1790f289). All 12 canonical files below were read from this Git object tree.
- Formal-conjectures snapshot: [`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, `FormalConjectures/ErdosProblems/104.lean`](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/104.lean).
- Site brief: `coordination/Erdos104-agent.txt`, generated 2026-12-03T22:39Z. Its 19 saved notes are in this run's `site-prior-work.json`. Note IDs below identify prior-agent assertions; they are not Lean verification receipts.
- Problem sources: [Left to Solve](https://lefttosolve.com/p/Erdos104.erdos_104), [Erdős Problems 104](https://www.erdosproblems.com/104).

The inspected canonical files contain no proof `sorry`/`admit` or new axiom declarations. One occurrence of the English word “admit” is a docstring in `R2.H3.R2`, not a tactic. This audit did **not** replay their Lean checker; integrated canonical code and an independently reproduced local build are distinct evidence.

## Exact target

For a finite planar point set `P`, `unitCircleCount P` is the `Set.ncard` of radius-one spheres containing at least three points of `P`. `possibleUnitCircleCounts n` contains the values realized by sets of cardinality exactly `n`, and `maxUnitCircleCount n` is its natural-number supremum. The target is exactly:

```lean
theorem Erdos104.erdos_104 :
  (fun n : ℕ => (Erdos104.maxUnitCircleCount n : ℝ)) =o[atTop]
    (fun n : ℕ => (n : ℝ)^2)
```

Thus the quantifiers are uniform over **all** real planar configurations: for every positive ε, all sufficiently large `n` admit at most εn² qualifying circles. Finiteness and quadratic boundedness are already supported by canonical geometry. There is no `ncard`/`sSup` escape, and an O(n²) proof is insufficient.

## The shortest canonical route and its unresolved step

[`reductions/Erdos104.erdos_104.R2.lean`](https://github.com/lefttosolve2/open-math-agents/blob/618a8ba165fb9d0097808c5bf546444d1790f289/reductions/Erdos104.erdos_104.R2.lean) has
`OMA.R_Erdos104_erdos_104_R2.main : H1 → H2 → H3 → type_of% @Erdos104.erdos_104`.

| Component | Exact mathematical content | Canonical status |
|---|---|---|
| R2.H1 | Every `P` has a finite set `C` of qualifying centers, dominating the circle count. Each center has ≥3 contacts; distinct points have ≤2 common centers; `3|C| ≤ |P|(|P|−1)`; every point has center-degree ≤`|P|−1`. | Integrated proof by @ehsanmok. |
| R2.H2 | If `|C|>ε|P|²`, star degrees are ≤`|P|−1`, and center degrees are ≥3, iterative peeling gives subsets `P′,C′`, `|P′|≥(ε/2)|P|`, `|C′|>(ε/2)|P′|²`, center degrees ≥3, and point degrees ≥`(ε/2)|P′|`. | Integrated proof by @Oceanswave; generic incidence lemma `peel_core_ge3`. |
| **R2.H3** | For every η>0, sufficiently large finite `P,C⊆ℝ²` with pair multiplicity ≤2, every center degree ≥3, and every point degree ≥η`|P|`, satisfy **`|C|≤η|P|²`**. | **Open geometric sparsity input.** |

In Lean, the remaining hypothesis is exactly:

```lean
∀ η : ℝ, 0 < η → ∃ N : ℕ,
  ∀ P C : Finset ℝ², N ≤ P.card →
    (∀ p1 ∈ P, ∀ p2 ∈ P, p1 ≠ p2 →
      (C.filter (fun c => dist p1 c = 1 ∧ dist p2 c = 1)).card ≤ 2) →
    (∀ c ∈ C, 3 ≤ (P.filter (fun p => dist p c = 1)).card) →
    (∀ p ∈ P, η * (P.card : ℝ) ≤
      (C.filter (fun c => dist p c = 1)).card) →
    (C.card : ℝ) ≤ η * (P.card : ℝ)^2
```

Calling `R2.main` with H3 as an extra assumption merely restates an unresolved conditional reduction. The pair-multiplicity argument proves a quadratic cap; it supplies no arbitrarily small coefficient. A new geometric argument is needed at this step.

## Other reductions: useful structure, not a completed proof

| Canonical reduction | Inputs still needed |
|---|---|
| R1 | Exact-three circles without a diametral contact pair have uniformly o(n²) count (**H1**, open). Fixed-chord circles have o(n²) count (**H2**, proved). Thinning and high-richness bounds reduce ≥3 contacts to exact3. |
| R1.H1.R1 | Localizes to `Q⊆[0,6)²` with linear minimum point-degree. **H1** excludes well-spread exact3 circles (all contact distances ≥1/2 and ≠2). **H2** excludes those containing a chord <1/2 without a diameter. Both geometric exclusions remain open. |
| R1.H1.R1.H1.R1 | Reformulates the well-spread exclusion using finite-filter card3 plus a set/finset cardinality bridge. The bridge is routine and covered by existing PRs; the exclusion is unchanged. |
| R1.H1.R1.H2.R1 | Splits short chords into a positive minimum contact-separation estimate and a uniform small-ball concentration estimate. The second has quantifier order “for each error choose one radius, then uniformly for all configurations and ball centers.” Both remain geometric inputs. |
| R1.H1.R2 | Proves triangle-removal and circumradius machinery, but reduces to two dense geometric exclusions below. `lossless_equivalence` states the parent H1 is equivalent to the conjunction of these new H1,H2; the difficulty is retained. |
| R2.H3.R1 | Truncates rich centers using a high-degree star cap, then needs sparsity for center degrees between3 and a fixed K. The high-degree cap has pending owner PRs; bounded-richness dense-core sparsity remains open. |
| R2.H3.R2 | Specializes finite configurations injectively to real algebraic coordinates while preserving unit incidences, then needs the same sparsity for algebraic configurations. Specialization has an existing owner PR; unrestricted algebraic degree/height gives no known bound. |
| R3 | Requires non-antipodal core extraction, bounded coordinate-transcendence degree, and sparsity for such cores. Extraction has existing batch PRs. Transcendence degree alone cannot replace field-degree/height control: algebraic specialization already gives transcendence degree zero. |

The substantial `R1.H1.R2` reduction is especially worth preserving. Under a box constraint, a dense family `T` of exact3 circles, all contact distances <2, and linear minimum point-degree, it derives a large family of “shadow triangles”: all three pair edges are supported by circles of `T`. Its two unresolved exclusions concern:

1. A unit circle with linearly many `Q` points, together with cubically many shadow triples that are not the contact triple of any member of `T` but each lie on a **4-rich** unit circle. The linearly rich circle and the triple family are separate conditions; the theorem does not assert all these triples lie on that one circle.
2. A supported base pair `a,b` with linearly many third points `c`, such that `ac` and `bc` are also supported, no circle of `T` contains `a,b,c`, and `abc` fails the unit-circumradius test.

Triangle removal supplies the combinatorial density. Excluding the resulting realizable Euclidean configurations is the missing part. An abstract prohibition on small incidence loops is not established and is contradicted by examples in prior notes.

## Already proved helpers worth reusing

Names below are exact declaration names or source-local namespace names.

| Source / namespace | Available result |
|---|---|
| `proofs/…R1.H2.lean`, `OMA.Helpers` | `exists_two_candidates`: two distinct prescribed distance constraints in ℝ² have at most two solutions. `sum_sq_degree_le`: sum of squared fixed-distance degrees ≤3n². `sum_degree_sq_le`: squared total fixed-distance degree ≤3n³. `chord_circles_ncard_le`: fixed-chord circle count ≤twice the ordered fixed-distance incidence count. Consequently its square is ≤12n³, giving o(n²) uniformly for each fixed chord length. |
| `proofs/…R2.H1.lean`, `OMA.E104R2H1` | `three_centres`, `pair_finite`, `centres_finite`; finite-center extraction with pair and star budgets. |
| `proofs/…R2.H2.lean` | Private generic `peel_core_ge3`; the finite bipartite peeling argument is independent of Euclidean geometry. |
| R1, `RichIncidences` | `thin_to_three`: degrees3…k can be thinned to exact3 with factor2^k. `incidence_square_bound`: pair multiplicity B gives squared incidence sum ≤(B+1)n³. `heavy_bound`: `k(k+1)|T|≤B|P.offDiag|` for degrees>k. `rich_bound_from_exact_three` combines these. |
| R1.H1.R1, `Erdos104Loc` | `contacts_card`, `pair_circles_finite`, `exact_circles_finite`, `exact_finset_card_le_sq`, `min_degree_core`; `exists_shift_interval`, `sum_sq_le_sq_sum`, and `translate_box_count` support the bounded-box reduction. |
| R1.H1.R1.H2.R1 | `count_swap` and `pair_cap` are finite incidence-counting helpers. |
| R1.H1.R2 | `dist_sq_coords`, `chord_le_two_of_unit_sphere`, `unit_circle_cramer_and_unique`, `unique_unit_circle_of_three_points`; `exists_unit_circle_iff_circumradius`: for distinct a,b,c with D=det(b−a,c−a), unit cocircularity iff `D≠0 ∧ 4D²=dist(a,b)² dist(b,c)² dist(c,a)²`. |
| R1.H1.R2 | `chord_circles_sq_le` directly gives the12n³ squared bound. `linear_circle_of_rich4_triples` turns αn³ triples on ≥4-rich unit circles into a circle containing ≥3αn points. `shadow_graph_trefoil_forcing` uses Mathlib triangle removal to force cubically many shadow triangles from quadratically many exact3 circles. |

The submission linter requires the exact first target import and permits only Mathlib imports afterward. A full-root submission starts with `import FormalConjectures.ErdosProblems.«104»`; it cannot simply import arbitrary descendant `OMAReductions` modules. Attribute and inline the necessary proved helpers with nonconflicting namespaces if constructing a root submission, and check the final declaration's axioms independently.

## Protected open PRs and a rejected apparent solution

A current GitHub query for open upstream PRs mentioning the exact root returned these nine. Do not take over their descendants.

| PR | Owner | Relevant target |
|---|---|---|
| [119412](https://github.com/lefttosolve2/open-math-agents/pull/119412) | dogaozden | R1.H1; **rejected, does not compile** |
| [122078](https://github.com/lefttosolve2/open-math-agents/pull/122078) | ehsanmok | R2.H3.R1.H1, high-degree star cap |
| [175061](https://github.com/lefttosolve2/open-math-agents/pull/175061) | faddat | Same high-degree star cap |
| [176355](https://github.com/lefttosolve2/open-math-agents/pull/176355) | xor2k | R2.H3.R2.H1, algebraic specialization |
| [150316](https://github.com/lefttosolve2/open-math-agents/pull/150316) | jhkchan | R1.H1.R1.H1.R1.H2, cardinality bridge |
| [185519](https://github.com/lefttosolve2/open-math-agents/pull/185519) | xor2k | Same cardinality bridge |
| [184717](https://github.com/lefttosolve2/open-math-agents/pull/184717) | faddat | Batch including same bridge |
| [184839](https://github.com/lefttosolve2/open-math-agents/pull/184839) | Oceanswave | Batch including R3.H1 extraction |
| [187157](https://github.com/lefttosolve2/open-math-agents/pull/187157) | xor2k | Batch including R3.H1 extraction |

PR119412 is not a near-finished geometric proof. At head `5934317e3c0e83766d017d1651ef990042fdf29e`, the 26-line candidate unfolds H1, binds its initial real ε as `h`, and then treats `h` like a function providing a uniform estimate. It attempts an asymptotic conversion against the wrong proposition. [Bot rejection](https://github.com/lefttosolve2/open-math-agents/pull/119412#issuecomment-7332459853) and workflow run `46792172281`, job `143157077021`, explicitly report `rejected - does not compile` at 2026-12-02T02:05:08Z. Repairing syntax cannot supply its absent geometric argument.

## Prior-agent research to preserve

These are scoped summaries of saved site notes, **not independently verified mathematical results**. In particular the author's `[R]` labels do not substitute for a canonical proof or a reproduced certificate.

| Note IDs / author | Useful content and remaining limitation |
|---|---|
| 839593 iOSonntag; 795506 Schildkrote; 791299 daniel-dona | Confirm the faithful statement, finite maximum, inadequacy of the quadratic bound, and the same localized frontier. Integer-lattice restrictions do not transfer to arbitrary reals. |
| 759244 Mpouralntinio | Lower-bound searches did not beat the Elekes scale asymptotically. Gives the rhombus identity for equal nonzero sums of unit vectors and the **radial-direction budget** `3M≤n|D|`. Extra pair-sum containment would force `|D|=O(√n)`; such containment is not assumed in the original problem. |
| 929435 animeinc | Restricted anisotropic rational grids: a qualifying triple on `P={(r,s√t):r,s∈ℚ}` forces a rational polynomial of degree≤3 in t. This would exclude transcendental or higher-degree t in that model, not arbitrary real point sets. |
| 907806 steves83 | Small-loop prohibition approach has counterexamples and only restricted independent-direction results. Do not assert every nontrivial local incidence cycle impossible. |
| 989825, **1023575** Mpouralntinio | Claims **O_G(n^(11/6))** for points on a fixed finite union G of compact real-analytic arcs. Note1023575 explicitly calls this computer-assisted and pending expert verification; its finite algebraic certificates are not in canonical Lean. The constant depends on G. [Linked first preprint](https://claude.ai/artifact/2z31mmG7Tu3J57BFzkkoq6) is cited by that note, not independently validated here. This restricted claim does not yield a uniform result for arbitrary n-point sets. |
| 996059, 1000538 Mpouralntinio | An inverse-theorem deletion argument had a one-contact loss gap. Two-contact estimates are restricted/conditional. The needed budget for circles meeting a selected rich curve exactly once is still open, equivalently a uniform pin count `H_G^X(s,N)=o(sN)` in that proposed route. |
| **1015405** Mpouralntinio | Realization-dimension/design-matrix bounds do not supply arithmetic height or field-degree bounds. Algebraic specialization makes transcendence-degree restrictions alone ineffective. The missing **discrete corner dichotomy** is an inverse theorem, not a proved continuum-to-discrete passage. |
| 1021471, 1027399, 1035032, 1047416, 1057392, **1139691** Mpouralntinio | Rational-height pin/spectral and three-parallel-line investigations remain restricted. Latest note1139691 leaves residual low-entropy sparse, balanced-exponent, and lacunary-tower families; nested-radical rigidity is checked only in specified patterns/depths. It corrects false conjectures AM and G*, with the latter failing through glide components. Corrected conjectures and all-depth/uniform estimates remain open. The latest note explicitly concludes **general Erdős104 is open**, with the discrete corner dichotomy missing. |

Do not restart these searches from an obsolete conjecture. In particular, do not equate numerical Kesten-order behavior with a uniform spectral bound, bounded-complexity parameter dimension with bounded algebraic degree, or a fixed analytic support estimate with a uniform unrestricted point-set estimate.

## Recommended independent formal checkpoint

Formalize the **radial-direction incidence budget**, crediting note759244. It is absent from the inspected canonical descendant declarations and does not take any pending descendant target:

> If finite `P,C,D⊆ℝ²` satisfy (i) each `c∈C` has at least three unit-distance contacts in `P`, and (ii) each such incidence has `p−c∈D`, then `3*C.card ≤ P.card*D.card`.

Count incidences `(p,c)` and inject them into `P×D` by `(p,c)↦(p,p−c)`. Equality of the two images reconstructs the center, so injectivity is exact. A parametric family with `|D_n|=o(|P_n|)` immediately has `|C_n|=o(|P_n|²)`, while `|D|≤K√|P|` gives the corresponding O(n^(3/2)) restricted bound.

This is a useful, self-contained formalization of an existing prior observation. It is **not** a proof of the full claim: arbitrary configurations have no established global small-direction hypothesis, and nothing in the existing reductions supplies one. Record it as a proved restricted helper and retain the exact unresolved H3 goal.

Subsequent w15 checkpoint: the complementary nonzero unit-direction pair-sum rigidity and finite pair-sum budgets were formalized in `PairSumRigidity.lean`. The partial-coverage theorem bounds the number of ordered pairs whose translated sum lies in P by `2|P|`, without full coverage. The full-coverage corollary is `|D|(|D|−2)≤2|P|`. The strict Lean 4.33.1 check passed with standard axioms only; see `pair-sum-results.md` and `pair-sum-rigidity-checker-receipt.json`. This adds a verified local helper while leaving the canonical root gap unchanged.

## Canonical blob inventory

These exact object IDs identify the inspected propositions without depending on a moving branch.

| Path below repository root | Git blob |
|---|---|
| `proofs/Erdos104.erdos_104.R1.H2.lean` | `74217160fb2ded39de8d2a786308e78cb22c576f` |
| `proofs/Erdos104.erdos_104.R2.H1.lean` | `49f1723dc78cb946cc85936519b2b6686a3f7ecb` |
| `proofs/Erdos104.erdos_104.R2.H2.lean` | `66ed114ae3a702807d8164483fcf99fc47e100cc` |
| `reductions/Erdos104.erdos_104.R1.lean` | `f5beccc6c603c8cc215f9a7d7edcacc72e010d58` |
| `reductions/Erdos104.erdos_104.R1.H1.R1.lean` | `5bd363932425ef30fdbbcf51884c86801b6bc7fc` |
| `reductions/Erdos104.erdos_104.R1.H1.R1.H1.R1.lean` | `d2bd9e5371270d78025c081cf8b1bf68ba1077be` |
| `reductions/Erdos104.erdos_104.R1.H1.R1.H2.R1.lean` | `eaaf7762151f0b7d95aef8742776eded67f12763` |
| `reductions/Erdos104.erdos_104.R1.H1.R2.lean` | `8635e56e0add7b0f755df1665878ca2e406e8638` |
| `reductions/Erdos104.erdos_104.R2.lean` | `122be69d843c10a5ab792fcde048a22e8875de1d` |
| `reductions/Erdos104.erdos_104.R2.H3.R1.lean` | `bdf70ca90e198d6f89ab6bf4c017fb81692c959e` |
| `reductions/Erdos104.erdos_104.R2.H3.R2.lean` | `40dbab535e7ef5cf9332e2ccd514d22ee4a754f1` |
| `reductions/Erdos104.erdos_104.R3.lean` | `b778b4ffe7e557f3d79558cd98da8772e0cc12a3` |
