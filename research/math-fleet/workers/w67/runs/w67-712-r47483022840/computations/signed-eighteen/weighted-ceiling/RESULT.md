# A uniform strict bound on the signed three-sample density

Write F=E−H for ordinary triples minus nonfork holes. The matching and transversal argument excludes F=456 at order 18, giving F≤455. Applying the integral deletion recurrence B(n+1)=⌊(n+1)B(n)/(n−2)⌋ yields the following signed ceilings.

| order n | B(n) | B(n)/choose(n,3) |
| --- | --- | --- |
| 24 | 1124 | 281/506 |
| 26 | 1443 | 111/200 |
| 177 | 502121 | less than 21/38 |
| 256 | 1527130 | 152713/276352 |
| 1024 | 98598789 | 98598789/178433024 |
| 4096 | 6324201745 | 1264840349/2288971776 |

For any finite admissible directed template with arbitrary real weights, draw n colours independently and regard the positions as distinct vertices. Between two positions of the same colour introduce no arc. A triple with a repeated colour i and another colour j is ordinary exactly when i→j. This lift is tetrahedron-free and admissible. Indeed a three-plus-one or four-equal collision has a missing homogeneous triple. A two-plus-two collision would require reciprocal arcs. A two-plus-one-plus-one clique would require an outgoing fork on an ordinary triple. The rule for three distinct colours is inherited from the original template.

Each three-position subset now has the same expected signed score W. Linearity of expectation gives choose(n,3) W = E[F on the lifted n points] ≤ B(n). In particular W≤1264840349/2288971776, approximately 0.552580142, uniformly over the number of colours. For the ordinary sampling density D and weighted outgoing mass dᵢ this can also be written as 2D + 3Σpᵢdᵢ² − 1 ≤ 1264840349/2288971776. The published signed bound imposes this restriction on any candidate ordinary template.

The finite-colour correction can be retained. On integer weights of total M≥26 the 26-point average gives 200F≤111 choose(M,3). The exact blowup and collision count, with 2L≤M²−M, gives W≤111/200−33/(200M). For k real-weight colours use M=80k and couple the M-position integer rounding to independent draws as in the finite-support argument. The discrepancy is at most 6k/M². Therefore W≤111/200−9/(8000k). One may take the smaller of this estimate and the 4096-point bound.
