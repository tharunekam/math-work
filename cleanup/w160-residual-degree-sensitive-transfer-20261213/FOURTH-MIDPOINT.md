# W160: fourth midpoint subdivision

Pinned third-level input d3d7f6df280951682e81cfb786338c303dd71683. Hosted run 49207205241 succeeded; actual compiler log contains 31 reports with only standard axioms (propext, Classical.choice, Quot.sound). Third-level 11 parent certificates reproduced with 2051 stationary-face tests.

Retain every certified first-, second- and third-depth region, and split each missing third-depth region into four closed midpoint triangles. The fourth-depth barycentric matrices are products of four first-depth matrices, with denominator 16. Greedy prefix partitions and positive combinations of complementary slack forms are unchanged. Each polygon is checked by a separately implemented exact determinant audit for feasibility, orientation, area and stationarity on every face. A complete parent must cover every missing fourth-depth region; prior regions are retained. Exact original graph and center authorship preserved.

```json
{
  "summary": {
    "tested": 15,
    "missing": 308,
    "trials": 62847,
    "fanChecks": 63648,
    "mixtures": 1943887,
    "quartersCovered": 141,
    "covered": 1,
    "failed": 14
  },
  "audit": {
    "triangles": 1,
    "missing": 308,
    "piecesChecked": 141,
    "areaChecks": 141,
    "vertexChecks": 545,
    "matrixChecks": 202,
    "faceChecks": 1414,
    "stationary": 618,
    "forward": 98,
    "complement": 103,
    "weighted": 1
  },
  "complete": [
    [
      0,
      12,
      145
    ]
  ]
}
```

Catalogue lower bound 17142619. No new registered whole-cell coverage or root proof; 991/1006 remains the baseline. Independent owner review and hosted replay required.
