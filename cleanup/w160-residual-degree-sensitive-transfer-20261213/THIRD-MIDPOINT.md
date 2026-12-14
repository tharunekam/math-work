# W160: third midpoint subdivision of remaining subquarters

Pinned input 7554635cbdc683f350a0bb80ad449fb7a9625eb1; hosted run 49199441298 succeeded. Its compiler log contains 31 actual axiom reports, all exclusively propext, Classical.choice and Quot.sound. The preceding nine parent certificates, 115 subquarters and 1862 stationary-face checks reproduced. 

For each remaining parent, retain the already covered first and second midpoint regions. Subdivide each missing second-level region into its four closed midpoint triangles. The integer barycentric vertex matrices are products of three of the four first-level midpoint matrices, with denominator 8. A new region is certified by the same greedy prefix partition and complementary weighted-slack test; the previous cover and new regions form a closed cover if every missing region is certified. No boundary consistency of witnesses is required. Exact arithmetic uses the original 524 centers and the original graph; all existing authorship retained. 

The independent determinant audit reconstructs all slack matrices from capacity data, checks feasible halves and complements, convex polygon orientation, normalized area and all stationary faces. A singular stationary system need not be solved: a minimum on the simplex chosen with minimal support has a nonsingular bordered stationarity matrix, since a nonzero kernel vector tangent to the face would allow a flat displacement to its boundary. This establishes the finite copositivity test, including degenerate cases.

```json
{
  "summary": {
    "tested": 26,
    "missing": 244,
    "trials": 34625,
    "fanChecks": 35718,
    "mixtures": 1068209,
    "quartersCovered": 167,
    "covered": 11,
    "failed": 15
  },
  "audit": {
    "triangles": 11,
    "missing": 244,
    "piecesChecked": 167,
    "areaChecks": 167,
    "vertexChecks": 758,
    "matrixChecks": 293,
    "faceChecks": 2051,
    "stationary": 907,
    "forward": 152,
    "complement": 140,
    "weighted": 1
  },
  "complete": [
    [
      0,
      2,
      442
    ],
    [
      0,
      3,
      256
    ],
    [
      0,
      4,
      256
    ],
    [
      0,
      16,
      186
    ],
    [
      0,
      16,
      400
    ],
    [
      0,
      16,
      466
    ],
    [
      0,
      16,
      476
    ],
    [
      0,
      18,
      155
    ],
    [
      0,
      18,
      156
    ],
    [
      0,
      18,
      334
    ],
    [
      0,
      18,
      506
    ]
  ]
}
```

Disjoint new parent count 11; catalogue lower bound 17142618. The registered whole-cell baseline remains 991/1006; this is not a new Lean declaration or a whole-problem proof. Independent owner review and hosted reproduction still required.
