# Fifteen-label invariant sections: complete local catalogue and exceptional exclusion

Scope: regular ternary translation geometry with (v,k,m)=(2187,3,27) and a linear order-three automorphism of Jordan type (3,3,1). The prior NO-SIXTEEN-LABEL-SECTION.md is already on W102 and establishes the upper bound 15. No root proof is claimed.

## Complete four-layer catalogue

Every layer has size at most six. Apply the universal triple bounds in LAYER-PACKING.md to every sorted triple of the four sizes. The ten remaining sorted profiles of total 15 are 4443,5433,5442,5532,6333,6432,6522,6531,6621,6630. The last contains an empty layer, so the submask enumerator must return the empty mask when the requested size is zero. The exact algorithm otherwise follows the earlier audited catalogue: normalize two largest layers independently by a single linear map T -> A, enumerate the other layers without normalization, and check all four cross-chart constraints. Normalize with ties retained. The existing centralizer generators act on this catalogue; each orbit is traversed and every image is checked for membership.

| Profile | YYZZ | XYYY | XXXX |
|---|---:|---:|---:|
|4443|0|0|0|
|5433|3294|9882|19764|
|5442|0|0|0|
|5532|3888|11664|23328|
|6333|1296|2592|4320|
|6432|3240|9720|19440|
|6522|1944|5832|12312|
|6531|1296|3888|7776|
|6621|324|1026|2160|
|6630|36|108|216|
|Total|15318|44712|89316|
|Centralizer classes|294|282|844|

For each class test every possible single-label extension against all local and cross-chart conditions. Counts of classes with 0,1,3 such extensions:
- YYZZ: 18,0,276.
- XYYY: 6,0,276.
- XXXX: 4,12,828.

Thus there are 149346 normalized patterns in 1420 classes. Forty classes have zero or one local size-16 parent; the remaining 1380 have three. These extensions are only in the four-layer relaxation, not in the full cap.

The direct traversal source is verify-fifteen-label-sections.mjs at e6904767b655baa55299deed140d2d708771339b (blob 93dd263cc74c107704599a88ecb77b26f6d2821d). It completed for YYZZ; the initial XYYY traversal timed out. The accelerated version caches the exact action on each single orbit label and all nine translations of every mask, using the same minimizing-shift formula. All three quadrangles completed; for YYZZ the two traversal versions agree. This is not independent geometry code. Cached source: verify-fifteen-label-sections-cached.mjs at b2f5d8a398245639e4871fea450b3b353b03f897, blob 7044e9c36e63d7a7068ce427b86616c93e532255. Run node FILE 0, 1 or 2. Complete representative manifests:
- fifteen-section-representatives-q0.json at e46ba3958b39df398824f69b55faad12292b30f0.
- fifteen-section-representatives-q1.json at ed6b8b16f61f853941c9642b0933240eae8da14d.
- fifteen-section-representatives-q2.json at 32b275e7324ca5face4d43305c304af3dcc29d42.

## Complete exclusion of the forty exceptional classes

A base now has 49 distinct points (four fixed H points and 15 exterior triples). To reach 112 choose 21 of the 216 nonzero-height labels. No zero-height label can be added by the established size-15 section bound. Reconstruct the physical orbit points and the pair and forbidden-triple tables exactly as in NO-SIXTEEN-LABEL-SECTION.md, with the chart bound 12, layer bound 6, and all nine section bounds 15, subtracting the fixed labels. No hyperplane cut is needed for these exceptional representatives. For the first representative of each quadrangle, directly compare the mixed-pair test with the slower full cap test on every candidate pair. Two exhaustive greedy-color traversals use opposite ordering; there are no search limits. They share the geometry and are not independent implementations of it. Every representative is taken directly from the manifest by the condition extensions.length<=1.

| Q | classes | primary clique nodes | secondary clique nodes | leaves |
|---|---:|---:|---:|---:|
|YYZZ|18|85334|113774|0|
|XYYY|6|5164|6734|0|
|XXXX|16|3826|6148|0|
|Total|40|94324|126656|0|

Published sources, each executed and read back byte-for-byte:
- verify-fifteen-sections-exceptional-q0.mjs at 907023ab2b4e7977a7639a4687a749909cb6f6aa.
- verify-fifteen-sections-exceptional-q1.mjs at 2065b01f24e8b783ccfa5c4c31e0312443f85b5a.
- verify-fifteen-sections-exceptional-q2.mjs at 54dbba01eaf7dcfe61fcccb3ccfe1103b622a107.

Consequently any actual 15-label section must lie in one of the 1380 remaining classes, all with exactly three local one-label extensions. The next step is to map triple deletions from the six known saturated representatives to these classes, verify coverage (not assume it), then transfer applicable integer incidence cuts in the exact parent coordinates and run the full-cap search. No remaining 15-label class is excluded here, no signed construction interval was reassigned, and there is no new Lean kernel verdict or upstream submission.
