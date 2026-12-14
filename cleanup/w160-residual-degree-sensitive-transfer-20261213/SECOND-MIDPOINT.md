# W160: second midpoint subdivision of residual complementary greedy quarters

Pinned input: 81dfa2497a1672a1ced9c00c59465a9fe0ddc64f; previous run 49192735888 completed successfully. Its exact replay certified 13 parents, 148 quarters; separate audit reconstructed 515 matrices and checked 3605 stationary faces. All 31 actual Lean reports list only propext, Classical.choice and Quot.sound. Artifact 16709640258 SHA-256 bca6401749fa49708d22d643c66e3c0c26f7b11ebb44c06f3ef7411f418752c4 (metadata read, not ZIP extracted).

For each of the 35 incomplete parents, keep the previously certified quarters unchanged. Replace every missing quarter by its four closed midpoint subtriangles. In original barycentric coordinates the 16 subtriangles have vertices given by integer products of the two midpoint matrices, divided by 4. Each is certified using the same affine greedy prefix-region and complementary weighted slack argument from MIDPOINT-GREEDY.md. A parent is certified if every subtriangle of every missing quarter is certified; boundaries are included since all regions are closed. This gives a finite cover without any compatibility assumption between selectors across the interfaces. Existing credits and registered statement unchanged.

Exact connector-side BigInt replay and separate determinant/area audit (no native Lean claim for this new computation):
```json
{
  "summary": {
    "tested": 35,
    "trials": 25715,
    "fanChecks": 29554,
    "mixtures": 793605,
    "quartersCovered": 115,
    "covered": 9,
    "failed": 26
  },
  "audit": {
    "triangles": 9,
    "piecesChecked": 115,
    "areaChecks": 115,
    "vertexChecks": 658,
    "matrixChecks": 266,
    "faceChecks": 1862,
    "stationary": 833,
    "forward": 157,
    "complement": 105,
    "weighted": 4
  },
  "complete": [
    [
      0,
      2,
      399
    ],
    [
      0,
      4,
      25
    ],
    [
      0,
      5,
      399
    ],
    [
      0,
      12,
      63
    ],
    [
      0,
      12,
      120
    ],
    [
      0,
      16,
      393
    ],
    [
      0,
      16,
      399
    ],
    [
      0,
      16,
      421
    ],
    [
      0,
      16,
      425
    ]
  ]
}
```
The new count adds 9 disjoint parents to the previously reproduced lower bound 17,142,598, giving 17142607. Total unresolved subquarters: 61. The separate audit checks coverage and feasibility within every certified subquarter and checks the parent classification against the previously certified quarters. Search is limited to original single-transposition/relocation candidate orders and the successful orders of the other quarters. No registered whole-cell improvement asserted; baseline 991/1006. The owner must independently review the exact packet before integration.
