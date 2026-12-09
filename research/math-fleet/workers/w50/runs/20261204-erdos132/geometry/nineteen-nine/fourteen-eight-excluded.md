# Fourteen-site subsets require all nine distances

Let \(A\) be a finite subset of the Euclidean plane. Write \(\Delta(A)\) for its positive realized distances and \(m_A(d)\) for the number of unordered pairs at distance \(d\). Assume

\[
|A|=19,\qquad |\Delta(A)|\le9,\qquad
\bigl|\{d\in\Delta(A):1\le m_A(d)\le19\}\bigr|\le1.
\]

Then every fourteen-site subset \(S\subseteq A\) satisfies \(|\Delta(S)|=9\).

The rarity threshold in this statement is nineteen and is measured in the complete ambient set \(A\). The proof uses that same ambient hypothesis when examining smaller subsets.

## Reduction to a nine-site seven-distance subset

Suppose \(|S|=14\) and \(|\Delta(S)|\le8\). The established ten-site seven-distance exclusion forces the diameter graph of \(S\) to have vertex-cover number at least five. The seven-circle cutoff gives at most six concyclic sites, and the six-collinear cutoff gives at most five collinear sites.

The endpoint-only rank checks summarized in `fourteen-eight-core.md` eliminate cover number at least six, all cover-five endpoint orders at least eleven, and the nine-endpoint cycle. These endpoint checks use the circle and subset-palette conditions available at fourteen. Consequently the diameter graph has exactly ten endpoints and a cover of size five.

Delete such a cover. The remaining nine sites, denoted \(T\), avoid the diameter and therefore use at most seven distances. This is the only conclusion needed from the ten-endpoint structure for the present proof.

## Nine-site subsets with a seven-site six-distance core

The complete conditional theorem is `nine-seven-with-seven-core-excluded.md`, pinned to `82f7eff548d468580a48fcfb65843874f4e2605a`.

The finite seven-site classification gives 1,724 unmarked nine-site patterns. Of these, 1,613 cannot reach fourteen on one fresh length. The other 111 fail the nineteen-site one-rare requirement.

The 64 moving seven-site records reduce to 62 complete observer charts after the regular heptagon and regular-hexagon exchanges. Their 36,769 spectra and 39,603 field grades produce 434 distinct nine-site patterns, all excluded in the stated enclosing-board setting. Eight of these patterns have positive-dimensional spectra. Their full eighth-variable checks contain 3,349 spectra and 3,661 field grades. The finite exceptions that reach fourteen fail the final nineteen-site rarity condition, while the generic branches have at most three possible observers.

It follows that every seven-site subset of \(T\) must use all seven distances.

## Saturated nine-site subsets

In this remaining case the diameter graph of \(T\) has vertex-cover number exactly three, by `nine-seven-high-diameter.md`. The high-cover endpoint checks, the eight-endpoint cover-four cases, and all 41 saturated heptagram cases are complete. The latter contribute 1,804 observer spectra and 2,277 irreducible grades, with zero residual profiles and zero nine-site patterns.

Deleting a three-site diameter cover leaves a six-site core with at most six distances. The exact exchange argument in `four-color-six-exchange.md` supplies a core with exactly five or six distances. Its exceptional four-color possibility consists of two concentric equilateral triangles. The three additional sites would have to form a third equilateral triangle, and the exhaustive color test with that geometric equality has no outcome.

The six-site catalogue is `seven-distances/certificates/L6.json` in `alonamit1729/planar-distance-sets` at `8c970143bd3ad3daa185e199a86cc5b365028025`. The complete finite pass grades all 20,229 templates and 21,726 field factors. It produces 57 nine-site words. Fifty-five close below fourteen, and two fail the final nineteen-site test. The finite census is pinned to `bdc86adea50fdc84f9de2035bb6788e48d177440`.

The finite pass retains 831 templates, of which 801 have five or six old distances. Every one of those 801 moving extensions is now complete. The final audit is pinned to `1d05b237ee78f092c0f5c22d261f017128141738` and reads an immutable snapshot at `8d1c9e113dcccba32eb28972e6a66e0b21038a1a`.

| Moving six-core calculation | Complete count |
| --- | ---: |
| Selected five- or six-color anchors | 801 |
| Individual observer spectra | 9,122 |
| Additional joint-profile spectra | 392 |
| Irreducible field grades | 11,097 |
| Retained individual generic profiles before pair intersection | 3,171 |
| Pair specializations tested | 12,536 |
| Distinct retained nine-site words | 50 |
| Missing anchors | 0 |
| Open field grades after the recorded repair | 0 |

The audit verifies the catalogue word, all seven first-spoke ranges, complete generic-profile counts, the exact union of finite and generic nine-site outcomes, and all index generations. The hereditary reductions use earlier complete receipts, with their immutable dependencies recorded in the successive index files. Older receipts preserve conservative larger candidate sets. Their blob hashes are retained in the aggregate, including rows written before the optional provenance fields were added.

The original receipt for template 17426 had two unresolved fields. Its explicit replacement at `73c37be8bf6a88e59dbc98b9d2fb17cb26f2020b` proves both have rank-one Gram matrices and hence six collinear pins. The final audit uses this replacement and records the original file as superseded.

## The fifty retained nine-site outcomes

Forty-seven have finite spectra. Thirty-one contain nine concyclic sites. Five have total-order upper bound ten in the one-fresh search, and eight have bound twelve. Three reach the fourteen-site search threshold and have final-order upper bound fifteen under the applicable nine-distance extension test.

The three moving patterns have complete exact treatments.

| Nine-site equality word | Completion argument |
| --- | --- |
| `000012212134546010012221006454345643` | The conic dihedral family has 885 finite observer spectra and 973 field grades, zero generic profiles, and finite total-order bound ten. |
| `011023323214456120203330206544415614` | The fixed-conjugate dihedral family has 473 spectra and 816 field grades. Each of its two oriented charts has at most three generic observer sites. Four finite grades reach fourteen, and every one has final-order bound eighteen. |
| `011230323211456102203303201645564111` | Every realization has all nine sites on one circle. |

The exhaustive geometric identifications and all 108 pair identities are pinned to `85388d3999dde85ac691bbeb08503382d9c51419`. The first moving exclusion is `nine-saturated-dihedral-fourteen.md` at `fd301b1e8a8e7df22f9f37ad86620cc51850b9f2`. The second is `nine-saturated-fixed-conjugate-fourteen.md` at `6f2045c94363a391367469643cc2451f80e7a1c3`, with its independent polynomial checker and complete receipt at `8b6bb330454389db41c746e0b671c7a1a6d3d356`.

For the second family, a reported final maximum of eighteen is the result of a compatibility enumeration truncated at nineteen. The allowed observers each introduce at least one fresh distance relative to the nine marked sites. The established ten-site seven-distance exclusion supplies this restriction in the ambient set \(A\). A putative completion to \(A\) would therefore give an allowed nineteen-site selection, which the enumeration excludes. This finishes those finite grades even though their one-fresh search reaches fourteen.

Every possible nine-site subset \(T\) obtained above is excluded. Thus \(|\Delta(S)|\ge9\). Since \(S\subseteq A\) and \(|\Delta(A)|\le9\), equality follows.

## Certificate and Lean transport status

The mathematical reduction and all reported exact-arithmetic enumerations are complete at the cited research commits. The final moving-case aggregation was executed in V8. The reserved native Node replay remains separately tracked, and its hosted queue does not supply a completed native receipt yet.

The root Lean theorem remains open. Its remaining transport obligations include the following components.

* Formalizing physical point sets as the indexed distance words used by the catalogues, with injective sites and injective positive squared-length labels.
* Connecting the exhaustive geometric catalogue and diameter-order classifications to their concrete, kernel-checked finite data.
* Exporting and checking the exact cubic Gram projections, saturation steps, field specializations, and coverage of exceptional parameters.
* Formalizing the reduction maps used in the finite-field observer upper bounds, including nonzero denominators, label separation, preservation of distinct compatible sites, and the exact radical recovery used by final rarity checks.
* Connecting all finite compatibility and multiplicity checks to the upstream unordered-pair definition of `rareDistances`.
* Assembling the circle, collinear, ten-site, and diameter-cover prerequisites with the completed nine-site exclusion to obtain the displayed physical fourteen-site conclusion.

The existing modules `PatternRestriction.lean`, `PatternSoundness.lean`, `InducedPalette.lean`, and `ResidueObserver.lean` provide parts of these interfaces. The research receipts contain the exact inputs and outputs required for the next checked-certificate stage.
