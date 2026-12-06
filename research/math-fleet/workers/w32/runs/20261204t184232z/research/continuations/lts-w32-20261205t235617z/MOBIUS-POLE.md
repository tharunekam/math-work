# Exact finite Möbius-pole optimization (research only)

For prescribed finite rational-coordinate disjoint colors A,B, all nonaffine complex Möbius transformations, up to similarity and reflection, are real inversion about a finite pole o not in A union B. Affine transformations here mean complex similarities, not arbitrary real-affine maps. Fix a in A. Write I_a(b)=(b-a)/|b-a|^2 and c=I_a(o). Then |I_o(a)-I_o(b)|^2=1/(|a-o|^4 |I_a(b)-c|^2). Thus if the whole palette has K with 2K<|B|, some distance at the pin a is shared by at least three B points. Their images under I_a lie on a single circle with center c, and are distinct, hence noncollinear. Consequently c is a circumcenter of a triple of I_a(B). If c=0 it corresponds to the similarity/infinite-pole case, which is separately checked. Every finite candidate is rational when the original coordinates are rational. This is a complete finite decision procedure below the half-size threshold for the prescribed point sets, over all real poles, not merely a finite box of integer poles.

With d_i=b_i-a and r_i=|d_i|^2, the center solves 2c dot (d_i r_j-d_j r_i)=r_j-r_i. Two such equations are solved by integer Cramer determinants, normalizing c=(x,y)/H. The pole is a+(xH,yH)/(x^2+y^2). Pinned equality can be tested using (H-2(x,y) dot d_i)/r_i; the omitted |c|^2 and common H do not affect equality. Full cross palette for o=(p,q)/h counts reduced fractions |a-b|^2/(|ha-(p,q)|^2 |hb-(p,q)|^2), omitting a common positive h^4. This counts actual scalar squared distances including every mixed pair. Independent image-coordinate recount omits a common h^2; hence counts agree. All rational comparisons are exact BigInt. Circle degeneracy and poles on points are excluded explicitly. Similarity baseline is exact. Search keeps the current best and discards only candidates whose pinned or complete palette exceeds min(floor((n-1)/2),best-1). A negative decision at that threshold is not a global Möbius minimum above the threshold.

Inputs: compact parity disks and alternating nearest tags from three previously committed separated-prime binary/ternary coordinate files at a2664d9dad00ce2cad9546b4d9e44d33f42feb9f, path research/math-fleet/workers/w32/runs/20261204t184232z/research/continuations/lts-w32-20261205t215444z/coordinates-{1,2,3}.json. Also an inverted compact n=32 positive control, using common exact integer scaling and a pole (17,9), tests recovery of a nontrivial real-pole improvement. These are new Möbius images, not the former tag-swapping search. Reproduce with node mobius-search.js coordinates-1.json coordinates-2.json coordinates-3.json. The source saves all masks and winner palettes. Only same-worker coordinate recount is performed; an independent human review and Lean verification are outstanding. This finite experiment does not imply an asymptotic construction or exclusion of other masks.

Results: 
```json
[
  {
    "name": "compact",
    "n": 16,
    "baseline": 8,
    "threshold": 7,
    "best": 8,
    "pole": null,
    "triples": 560,
    "noncollinear": 520,
    "distinctCenters": 216,
    "pinned": 32,
    "valid": 24,
    "full": 24,
    "improvements": [],
    "independentCount": 8
  },
  {
    "name": "compact",
    "n": 32,
    "baseline": 15,
    "threshold": 14,
    "best": 15,
    "pole": null,
    "triples": 4960,
    "noncollinear": 4896,
    "distinctCenters": 2196,
    "pinned": 28,
    "valid": 20,
    "full": 20,
    "improvements": [],
    "independentCount": 15
  },
  {
    "name": "inverted-compact-control",
    "n": 32,
    "baseline": 998,
    "threshold": 15,
    "best": 15,
    "pole": [
      "0",
      "0",
      "1"
    ],
    "triples": 4960,
    "noncollinear": 4896,
    "distinctCenters": 2197,
    "pinned": 29,
    "valid": 21,
    "full": 21,
    "improvements": [
      {
        "pole": [
          "0",
          "0",
          "1"
        ],
        "count": 15
      }
    ],
    "independentCount": 15
  },
  {
    "name": "compact",
    "n": 64,
    "baseline": 29,
    "threshold": 28,
    "best": 29,
    "pole": null,
    "triples": 41664,
    "noncollinear": 41434,
    "distinctCenters": 20997,
    "pinned": 2,
    "valid": 2,
    "full": 2,
    "improvements": [],
    "independentCount": 29
  },
  {
    "name": "sparse-block-1",
    "n": 16,
    "baseline": 251,
    "threshold": 7,
    "best": 251,
    "pole": null,
    "triples": 560,
    "noncollinear": 560,
    "distinctCenters": 560,
    "pinned": 0,
    "valid": 0,
    "full": 0,
    "improvements": [],
    "independentCount": 251
  },
  {
    "name": "sparse-block-1",
    "n": 32,
    "baseline": 953,
    "threshold": 15,
    "best": 953,
    "pole": null,
    "triples": 4960,
    "noncollinear": 4960,
    "distinctCenters": 4960,
    "pinned": 0,
    "valid": 0,
    "full": 0,
    "improvements": [],
    "independentCount": 953
  },
  {
    "name": "sparse-block-1",
    "n": 64,
    "baseline": 3534,
    "threshold": 31,
    "best": 3534,
    "pole": null,
    "triples": 41664,
    "noncollinear": 41664,
    "distinctCenters": 41664,
    "pinned": 0,
    "valid": 0,
    "full": 0,
    "improvements": [],
    "independentCount": 3534
  },
  {
    "name": "sparse-block-2",
    "n": 16,
    "baseline": 245,
    "threshold": 7,
    "best": 245,
    "pole": null,
    "triples": 560,
    "noncollinear": 560,
    "distinctCenters": 560,
    "pinned": 0,
    "valid": 0,
    "full": 0,
    "improvements": [],
    "independentCount": 245
  },
  {
    "name": "sparse-block-2",
    "n": 32,
    "baseline": 962,
    "threshold": 15,
    "best": 962,
    "pole": null,
    "triples": 4960,
    "noncollinear": 4960,
    "distinctCenters": 4960,
    "pinned": 0,
    "valid": 0,
    "full": 0,
    "improvements": [],
    "independentCount": 962
  },
  {
    "name": "sparse-block-2",
    "n": 64,
    "baseline": 3569,
    "threshold": 31,
    "best": 3569,
    "pole": null,
    "triples": 41664,
    "noncollinear": 41664,
    "distinctCenters": 41664,
    "pinned": 0,
    "valid": 0,
    "full": 0,
    "improvements": [],
    "independentCount": 3569
  },
  {
    "name": "sparse-block-3",
    "n": 16,
    "baseline": 246,
    "threshold": 7,
    "best": 246,
    "pole": null,
    "triples": 560,
    "noncollinear": 560,
    "distinctCenters": 560,
    "pinned": 0,
    "valid": 0,
    "full": 0,
    "improvements": [],
    "independentCount": 246
  },
  {
    "name": "sparse-block-3",
    "n": 32,
    "baseline": 934,
    "threshold": 15,
    "best": 934,
    "pole": null,
    "triples": 4960,
    "noncollinear": 4960,
    "distinctCenters": 4960,
    "pinned": 0,
    "valid": 0,
    "full": 0,
    "improvements": [],
    "independentCount": 934
  },
  {
    "name": "sparse-block-3",
    "n": 64,
    "baseline": 3454,
    "threshold": 31,
    "best": 3454,
    "pole": null,
    "triples": 41664,
    "noncollinear": 41664,
    "distinctCenters": 41664,
    "pinned": 0,
    "valid": 0,
    "full": 0,
    "improvements": [],
    "independentCount": 3454
  }
]
```
