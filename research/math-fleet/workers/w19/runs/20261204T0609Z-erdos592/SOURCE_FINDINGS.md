# Erdős 592: primary sources, exact frontier, and reusable code

Prepared 2026-12-04 for lane w19. This is a source audit and research decomposition, not a proof of the root theorem. No remote claims, notes, or repository files were changed by this scout.

## Exact mathematical boundary

Write `P(β)` for the actual upstream predicate `OrdinalCardinalRamsey (ω ^ β) (ω ^ β) 3`, under the hypothesis that β is countable. The established classification outside the remaining family is:

| Exponent β | Literature verdict |
|---|---|
| 0, 1, 2 | Positive |
| β ≥ 3, β not an ω-power | Negative, Galvin–Larson |
| β = ω^γ and expanded ω-CNF of γ has one or two terms | Positive, Schipperus |
| β = ω^γ and expanded ω-CNF of γ has at least four terms | Negative, Schipperus |
| β = ω^γ and expanded ω-CNF of γ has exactly three terms | Remaining family |

Here repeated terms count separately. The remaining γ are precisely the nonincreasing sums `ω^ξ₁ + ω^ξ₂ + ω^ξ₃`, with `ξ₁ ≥ ξ₂ ≥ ξ₃`. An arbitrary unsorted sum of three indecomposables is not an exact description: for example, `1 + 1 + ω = ω` has only one expanded CNF term. The least remaining instance is β = ω³, and the ordered graph has type α = ω^(ω³). A positive proof only at that endpoint would not classify all three-term γ.

The general family might in principle require a finer classification. Uniformity across all three-term γ must be proved, not assumed from the least case. Defining the answer using the original Ramsey property on the remaining class would leave the mathematical question unresolved.

## Primary material retrieved and read

### Schipperus

R. Schipperus, *Countable partition ordinals*, Annals of Pure and Applied Logic 161 (2010), 1195–1215, DOI https://doi.org/10.1016/j.apal.2009.12.007.

Full archived TeX obtained from https://users.math.cas.cz/~jech/library/schipperus/countable.tex and saved as `schipperus-countable.tex`. It is an archived prepublication text, so its numbering must not be silently identified with journal numbering. In particular, the journal results are commonly cited as Theorems 28 and 29, while the archived text has a longer sequence of numbered results. The archive contains obvious typographical defects; use the journal or an independently checked reconstruction for exact formal statements.

Useful source sections in this local file:

| Lines | Content |
|---|---|
| 295–363 | Nested ladders |
| 364–584 | Tree representation |
| 684–810 | Good partitions |
| 811–977 | Collapsible ladders |
| 978–1103 | Actual Architect–Builder game |
| 1104–1199 | Ramsey dichotomy |
| 1200–1592 | Builder branch and large homogeneous set |
| 1593–2090 | Simultaneous triangle construction |
| 2091–2138 | Positive theorem and Erdős–Milner assembly |
| 2139–2399 | Negative constructions |

The text isolates simultaneous triangle construction as the part depending on both the number of indecomposable summands and the desired clique size. The indecomposable construction uses the special initial ladder value β(0) = 0 to separate the two Architect move sets on a shared tree. This cannot simply be reused for an arbitrary three-term exponent.

The actual game has a causal restriction absent from many schematic amalgamation arguments. Once play is on one tree, it stays there until a distinguished terminal or the final terminal is completed. A local future slot in the other tree does not permit its Builder moves to be made immediately. Architect moves also depend on the entire actual earlier history; changing numerical maxima changes both successor quotas and future strategy inputs.

The negative section provides the two-, three-, and four-term counterpatterns. For three terms it gives the alternating nine-run K4 obstruction with heights `(3,3,1,3,2,3,1,3,3)`. For four terms it gives a triangle obstruction. The prior brief already records a genuine triangle in the three-level nine-run graph and an obstruction to finite triangle-free edge recoloring; that route should not be restarted.

### Galvin–Larson

F. Galvin and J. A. Larson, *Pinning countable ordinals*, Fundamenta Mathematicae 82 (1974/75), 357–361, DOI https://doi.org/10.4064/fm-82-4-357-361.

Publisher record: https://www.impan.pl/en/publishing-house/journals-and-series/fundamenta-mathematicae/all/82/4/100687/pinning-countable-ordinals . The record's actual download link https://www.impan.pl/shop/en/publication/transaction/download/product/100687 succeeded. `galvin-larson.pdf` is the complete five-page article scanned onto three PDF sheets. Rendered sheets `gl-page-1.png` through `gl-page-3.png` and OCR files are present. The ordinary `pdftotext` file is empty because this is a scan. OCR is only a navigation aid; formulas were checked visually on the scan.

Theorem 2 characterizes pinning to ω³: for countable exponent η, ω^η pins to ω³ exactly when η is decomposable and η ≥ 3. Theorem 9 draws the Ramsey consequence: a countable partition ordinal is 0, 1, ω², or ω^(ω^ξ). The elementary pinning pullback combined with Specker's triangle-free obstruction gives the negative direction relevant to β.

A potentially reusable technical source is Lemma 7 on article p359: for countable η, limit λ > ω, and a map η² → λ, there is a subset of domain type η whose image type is < λ. Its proof either takes a whole fiber whose image is small, or enumerates the countable set of η many blocks and selects one point per block with strictly increasing images. Theorem 8 iterates this lemma three times on cofinal blocks, then uses a three-case distribution argument to prove nonpinning for an indecomposable exponent. These are known results, not new progress on the three-term Ramsey frontier.

### Darby

C. Darby, *Negative Partition Relations for Ordinals ω^(ω^α)*, Journal of Combinatorial Theory B 76 (1999), 205–222, DOI https://doi.org/10.1006/jctb.1999.1903, publisher PII `S0095895699919032`.

The primary publisher abstract was retrieved and confirms decomposability-dependent negative results for finite targets 4 or 6. A full-text download attempt returned a site-unavailable HTML page, saved as `darby1999-download`; that file is not the paper. The explicit negative patterns needed for this scout are already available in Schipperus's full primary text. Prior note 1028811 refers specifically to Darby Definitions 3.2 and 3.5 and Tyros Theorem 17; its prose and Lean finite certificate remain author-recorded partial results rather than independently reconstructed full Darby formalization.

## New unreviewed manuscript and its unresolved step

Haojia Jiang's repository https://github.com/noneNAME114/erdos592-three-summand at commit `99e67ee8c51297e17c3aad93aecd158114a76158` contains *The First Three-Summand Case of Erdős Problem 592*. Its README reports an APAL submission on 2026-12-03, manuscript APAL-D-26-00295, with Muse/Claude assistance. This is a newly posted author claim, not an accepted or formally verified theorem.

The PDF and text are local as `noneNAME114-three-summand.pdf` and `.txt`. Its scope is expressly only γ = 3. A full audit is in `MANUSCRIPT_AUDIT.md`. The material does not close the gap: the required joint realizability inference is attributed to reduction base cases that are absent from the cited proof. Generic cardinality slack and a terminating measure do not establish that a legal simultaneous step exists. The manuscript also asserts arbitrary serialization of events despite the source game's switch discipline.

## Lean source search

1. The reported `Erdos592Partial` 6196-line bundle by @pt50e071-cmyk was not recovered. GitHub code searches for the namespace and the stated SHA returned no indexed match; a guessed repository returned 404. This only reports the search outcome. Its existence or claimed kernel checks have not been independently confirmed. The supplied brief records the exact bundle SHA256 `9182e62f01a37c399961c959f7a595f09833ddb3aaa11b7fa71771275c54d0db`, plus older 4596- and 2456-line bundles.

2. https://github.com/noneNAME114/erdos592-lean at `2deb47dd5592061ad0dda1869d762cb958a96839` is a different partial development. Its reviewed source supplies Ramsey encoding equivalences, ordinary Ramsey at ω, and finite labelled-tree definitions/inversion. It does not supply the W₃ order-type theorem, game dichotomy, or simultaneous construction. Its named three-summand propositions are definitions, not theorems. Its general-family definition omits countability and does not sort indecomposable summands. The progress note labels ordinary `PartitionRel ω` as Chang's result, although the actual Chang target is ω^ω. No explicit license was observed in its tree.

3. https://github.com/jaredwilder/erdos592-ordinal-ramsey at `d1674a0184cb8fa51f050a6e90c51ec3c6bff0aa`, Jared Wilder, Apache-2.0, provides a useful classification framework. Exact source snapshots, README, and license are under `jaredwilder-reference/`. `Erdos592Frontier.lean` defines the expanded CNF coefficient count, partitions exponents into five classes, proves their exclusivity and the least three-term instance, and proves β = 0 directly. `Erdos592Reduction.lean` carries the literature verdicts as explicit hypotheses. It neither proves the known general verdicts nor solves the remaining class. Its historical Lean/Mathlib pin differs from current upstream; its locally copied Ramsey predicate should be replaced or bridged to the canonical upstream definition. When instantiating literature hypotheses, restrict them to countable exponents; the file's abstract hypotheses quantify over all ordinals and are not unconditional literature theorems.

4. Parent recovered the accepted @aliuyar1234 Erdős 591 proof at `research592/Erdos591.upstream.lean`, upstream commit `618a8ba165fb9d0097808c5bf546444d1790f289`. Its actual `LabelledGame`, `Script`, `Weave`, and height-two proof APIs are materially stronger foundations than the newly posted definition-only development. Preserve attribution on reuse. No copying or compiling of that source was done by this scout.

## Concrete research target after the audit

The exact finite-height gap is causal simultaneous compatibility, not termination. For a construction that writes both labels of each shared node immediately, orient each edge of the three-tree tournament toward the pair game's currently active tree. A tree can advance synchronously only when it is active in both incident games. A directed 3-cycle therefore blocks that synchronous step. With the convention that arrows start at the active tree, the state `A→B, A→C, B→C` has source A; an AC-only switch yields `C→A→B→C`, whereas an AB-only switch leaves a source B. The schedule must control which cut arrives first.

This gives a concrete sufficient lemma to attack: a height-three invariant on the two cut frontiers of each shared tree that ensures an allowed source event can always be chosen, preserves common underlying tree/interval-maximum compatibility, and excludes the forbidden one-edge switch. It must explicitly retain actual histories and unbounded Architect responses. An asynchronous construction can instead buffer one pair-specific label, but then needs a separate proof that a later history-dependent cardinality demand remains compatible with the earlier chosen common maximum. Neither statement follows from per-label cardinality bounds.

The frontier teammate has independently implemented the exact causal/interval-maximum scheduling model and is pursuing the finite-height structural route; this scout will not duplicate it. All prior full HeightThreeGame dead-end notes were extracted without lease data into `height-three-prior-notes.md`. The earlier finite searches and named S/U/M/SP schedules are evidence and partial cases only. Their unresolved adaptive class remains D ≥ 2, endpoints (1,1), (1,2), or (2,1), with no height-3 Y-boundary aligned at an X superblock boundary.

No complete three-term theorem, explicit root classification, or valid upstream submission was produced by this source task.
