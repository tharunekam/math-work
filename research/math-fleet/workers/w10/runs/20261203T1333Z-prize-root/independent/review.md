# Independent exact-artifact review: MO341854

**Result: pass.** I found no mathematical or formal-statement defect in the unchanged 901-line proof. It proves the whole registered general existence theorem, including every admissible dimension, rather than only the first outstanding case or a helper lemma. This is an independent manual and static review. The parent is running the current official checker; I did not run Lean or touch the runtime lock.

## Exact artifact

| Item | Verified value |
|---|---|
| Target | `mo-341854` |
| Proof | `proofs/mo-341854.lean`, 41,359 bytes, 901 lines |
| Proof SHA256 | `dfdf39d49e22a936c9b4cda659e7948264adf2db64ada12f69cb31aaca06c69c` |
| Registered statement SHA256 | `fcc6235da321b489f1117aba299fcc55d77acaaaf9ab5c3cc411078eb4879a46` |
| Canonical commit compared | `d61454e96eda304c0866bf78fa53f2c8ba011321` |
| Current statement comparison | Byte-for-byte equal to the saved registered statement |
| Final declaration | `OMA.solution` |
| Final guard | `theorem OMA.solution : type_of% @OMA.S_mo_341854.main := by` |
| Imports | Only `OMAStatements.S_mo_341854` |

The final guard occurs once. The source target is referenced twice, both through `type_of%` as a type: in the theorem reducing the result to generic parameters, and in the final theorem. There is no call to the placeholder theorem as a proof. A scan found no `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `run_tac`, `implemented_by`, `sorryAx`, `#eval`, or kernel/debug option escape. Static scanning alone is not a transitive axiom audit; the exact hash is additionally covered by the saved prior receipts described below.

## What the theorem actually establishes

For every pair of natural numbers n and k satisfying n² = 1 + k(k+1)/2, the proof supplies k complex n-by-n matrices Mᵢ, each satisfying Mᵢ² = I, and chooses one of MᵢMⱼ or MⱼMᵢ for each unordered pair. The identity, all generators, and precisely those selected pair products are both linearly independent over the complex numbers and spanning. The size-11, 15-generator question is one instance. The proof is not restricted to finitely tested dimensions.

The exact number of slots is 1 + k + choose(k,2) = n². Dimension zero is excluded by the arithmetic premise. Dimension one forces k = 0 and is proved directly using the identity as a basis.

## Mathematical review

### 1. Local rank witnesses certify the union of options

For an arbitrary subfamily with e pair slots, the dimension identity implies k ≥ n and k(k−1) ≤ 2n(n−1). Averaging over n-element subsets therefore produces a subset J containing at least e/2 selected internal edges.

The coordinate assignment makes both orientations of every selected internal edge distinct off-diagonal matrix units. Since there are at least e such orientations, they can be used to witness e independent columns. Selected singleton slots whose indices lie in J use separate diagonal cells. Selected singleton slots outside J can independently use any remaining matrix cells, because their left and right vectors are separate variables. The identity slot uses the independently variable matrix Q. There are enough cells because the subfamily has at most n² slots.

The source function `src : s → s` is deliberately not required to be injective. This is correct: a local minor certifies the dimension of the span of the **union of all choices** in the subfamily. It may use both orientations offered by one edge. It is not yet an independent representative selection. The later Rado step performs that selection, one representative for each original slot. This quantifier distinction is respected throughout the proof.

### 2. The linear Hall theorem is proved, not assumed

The code proves closure of tight subfamilies under unions using submodularity of span dimension. For a selected slot j, it takes the union U of all tight subfamilies avoiding j, then chooses a vector from the j-th option set outside span(U). Such a vector must exist by applying the original rank inequality to U together with j.

Replacing the j-th option set by this singleton preserves the rank inequalities. Tight subsets gain a dimension from the chosen vector; nontight subsets already have a whole dimension of slack. Repeating this process over every slot produces singleton option sets whose total rank equals the number of slots, hence independent representatives. There is no unproved invocation of Rado's theorem hidden in an import.

### 3. Local witnesses become one simultaneous global point

For every subfamily, one coordinate minor is chosen and its determinant is expressed as a multivariate polynomial. The explicit local specialization makes the matrix of that minor the identity, so its determinant polynomial is nonzero.

The code adds the polynomial det(Q) and every pairing wᵢᵀ adj(Q) vⱼ, including diagonal pairings. Each of these additional polynomials is shown nonzero by an explicit specialization. The product of the finitely many nonzero polynomials is nonzero. Polynomial extensionality over the infinite field of complex numbers gives a point at which none vanishes. Thus every rank inequality and every normalization denominator hold for the same parameters. No interchange of incompatible local choices is used.

### 4. The selected representatives yield actual involutions

The normalized rank-one matrices use adj(Q), so no rational-function polynomial argument is required. Nonzero diagonal pairings prove idempotence. Nonzero cross pairings recover the chosen oriented rank-one products up to nonzero scalar multiples.

Right multiplication by adj(Q) carries the representative span into the span of the identity, idempotents, and selected oriented products. The determinant condition makes this transformation invertible: applying it to XQ yields det(Q)X. The latter span is therefore the entire matrix algebra.

The replacement Pᵢ ↦ I−2Pᵢ is proved to square to I. The expansion of each product recovers PᵢPⱼ using the identity and singleton columns with nonzero scalars 2 and 4. The involution products consequently span. Since their number is exactly the dimension n², they are linearly independent as required. The proof explicitly preserves the same chosen orientation for each pair.

## Original-source and scope review

I freshly read the [original MathOverflow question](https://mathoverflow.net/questions/341854/matrices-whose-pairwise-products-form-a-basis). Its dimension equation, the highlighted (11,15) example, and its general existence question match the registered target. The source's discussion raises the order of products as a genuine issue.

The registered statement and the prior independent source review cite the author's [ordering clarification](https://mathoverflow.net/questions/341854/matrices-whose-pairwise-products-form-a-basis#comment854528_341854), allowing an ordering choice. The current public web extraction hid that final comment behind “Show 1 more comment”; clicking and opening the anchor did not expose its exact text. Consequently this review independently confirms the visible question and exact registered formulation, while the precise author-comment quotation retains the provenance of the saved source review. This limitation does not affect the exact registered-theorem check.

The theorem existentially chooses the orientation of each unordered pair. It does not establish the stronger statement for every orientation fixed in advance, and it does not claim a commutator version. The original descriptive request for a nice construction is not an additional registered Lean proposition. The two-family proof provides the mathematical construction through generic parameters and rank-one idempotents. No exhaustive claim of historical priority, prize award, upstream acceptance, or merge is inferred.

## Written proofs and stronger refinement

`proof-two-family.md` follows the actual Lean argument using independent left/right vector families and complex oblique projections. I found the correspondence accurate.

`proof.md` is a separate stronger ordinary mathematical argument. Its rank proof decomposes symmetric and skew-symmetric parts, obtains the two bounds t + min(S,t+L) ≥ e+L using the averaging and outside-edge inequalities, and obtains a common point by finite polynomial avoidance within the positive definite region. Congruence then gives symmetric real reflections. Rational approximation of the reflection vectors preserves the nonzero basis determinant and yields rational entries. I found no defect in those steps. This stronger rational symmetric claim is not the assertion certified by the submitted `OMA.solution`; publishing language should keep that distinction explicit.

## Existing checker evidence and disposition

The saved official verdict records acceptance for this exact proof hash with target `type_of% @OMA.S_mo_341854.main` and transitive axioms limited to `propext`, `Classical.choice`, and `Quot.sound`. The saved independent receipt repeats that hash and records a separate fully expanded quantified `audit_exact` theorem with the same three axioms. Its log shows no `sorryAx` dependency. The warning on the imported statement's placeholder is separated from the final theorem audit.

This review did not reproduce those compiler executions and does not replace the parent's current official-checker receipt. **Recommendation: proceed with the existing PR's clean-base repair using unchanged proof bytes once that current check succeeds.** Upstream completion must be recorded only after the proof is observed on canonical main.

No original proof, statement, checker input, runtime lock, or branch was changed. This review wrote only `review.json` and `review.md` in its assigned review directory. The JSON records hashes of every substantive saved artifact read.
