# Direct signed normalization of a four-distance six-point set

Every ordered six-point word with four available hue names first passes through one of 21 four-site roots and one of 269 five-site roots. At each step a single explicit inclusion identifies either a signed impossible subword or the next positive representative. At six sites exactly 111 representative words remain. The test applies to arbitrary site orders and permits unused hue names.

| Sites | Input labelings or stars | Positive embeddings | Signed four-site embeddings | Signed five-site embeddings | Signed six-site embeddings |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4 | 4,096 | 4,092 | 4 | 0 | 0 |
| 5 | 5,376 | 2,827 | 27 | 2,522 | 0 |
| 6 | 275,456 | 715 | 1,873 | 239,108 | 33,760 |

The source IDs refer to the 11,151-word table in `six-pin-pair-direct/sources.txt`. Exactly one order-four, 233 order-five, and 4,835 order-six signed source words occur. All 5,069 already have lower-page Gram identities. Earlier hereditary masks supplied 34,475 of the six-site rows. For the other 240,981 six-site stars, the replay finds an explicit four- or five-site forbidden subword. The generator independently verifies the full set of edges of each witness, all vertex and hue bounds, and injectivity of both maps. There are no unresolved rejection categories.

Each compact row gives signed target, site map, and hue map in base 36 with slash separators. Nonnegative target values name the positive list for the next size. A negative value −s−1 names signed source s. The maps use little-endian four-bit digits, one for each source vertex or hue. Each section starts with the zero-based previous-root number. At order four there is one input section and the raw six digits of the base-four edge word vary from 0 to 4095. At the later orders each row index is the base-four code of the new site's distances to the ordered old sites.

The standalone replay command is `node lower-direct/check.mjs .` from this packet directory. The numerical replay does not itself certify the corresponding Lean aggregate or the complete eleven-site theorem.
