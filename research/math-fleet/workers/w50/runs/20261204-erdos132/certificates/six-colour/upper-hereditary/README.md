# Upper hereditary reconstruction of the complete six-distance catalogues

Given coverage at seven sites by the 4,667 primary six-or-fewer-colour words, the positive lists alone force upper coverage by all 1,565 words at eight sites, all 635 at nine, and all 228 at ten. The computation uses only edge equality on finite complete graphs. Realizability of the individual retained words is unnecessary for this upper bound. This independent replay has executed in JavaScript. A complete Lean finite-generation proof remains an independent obligation.

| Sites | Prior patterns | Rooted gluings | Passed every one-site deletion | Covered positive orbits | Uncovered |
| --- | ---: | ---: | ---: | ---: | ---: |
| 8 | 4667 | 639396 | 13180 | 1565 | 0 |
| 9 | 1565 | 70446 | 5559 | 635 | 0 |
| 10 | 635 | 19074 | 2125 | 228 | 0 |

Number the first (n-1) vertices by their canonical parent chart. The deletions of its last site and of the remaining new site share (n-2) vertices. Try each deletion of every second parent and every simultaneous vertex and hue bijection on the common graph. Transfer the new site's spokes and give the single undetermined edge each of the six hues. Delete each remaining site and require membership in the prior catalogue. Exact isomorphism of the full word against the new positive catalogue identifies every survivor. Vertex and hue degrees restrict the possible bijections and every accepted bijection checks all edges. All six hue names are available, including colours absent on a common face.

The code specializes the earlier five-colour verifier at `9f910ca8fb7f56e54c72be428b2931a4fcd8dad1`. It enumerates hue bijections directly inside matching colour-signature classes. Its input files are `L7.json` through `L10.json` from the pinned primary classification. The full rooted output is reproduced byte-for-byte by `node verify-upper-six.mjs path/to/seven-distances/certificates output.json`. The output SHA-256 is `1aeb352d714d8fb8353158a57be45457aba0f56e7c8f46f43a3dd987d1c75205`. The 635-row selection calculation in the neighbouring `NineShortMatchingIndex.lean` distinguishes the 470 signed nine-site charts from the 165 incompatible short-matching rows. [Primary input](https://github.com/alonamit1729/planar-distance-sets/tree/f60293a1805d5574a842e128c09d9d1d884dc78c/seven-distances/certificates)
