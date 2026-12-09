# Exact golden-field recovery at the eleven-site cap boundary

Parent 21a3915469f5a8bd08181d8f6562ec63c390bbf1. Independent characteristic-three support; no root filing or ownership mutation.

The previous cap census retained two affine classes. Higher precision Hensel exploration suggested integral linear combinations of a common quadratic parameter. The following certificate is exact and does not depend on the precision or heuristic reconstruction. Put t²−3t+1=0 with t reducing to encoded F81 element 75 (the field convention is F3[X]/(X⁴+X−1)). Both roots t=(3±√5)/2 are real. In label order 1,2,43,44,75,76,77 the squared-distance vectors are:

A: 1, 3t−1, 1+2t, 5t−1, t, 1+t, 4t−1.
B: 1, 8−3t, 4−t, 11−4t, 15−5t, 1+t, 29−11t.

The point lists and tables are in w50_cap11_golden_exact.js. Its independent integer pair arithmetic in Z[t]/(t²−3t+1) verifies all doubled Gram identities, exact positive distances and a positive unit 2x2 Gram determinant in both real embeddings. It also recomputes the full rank 29 of the normalized residue Jacobian, without reliance on the earlier Hensel replay. Run node w50_cap11_golden_exact.js. Exact output:

```json
[
  {
    "pts": [
      0,
      1,
      3,
      5,
      10,
      23,
      27,
      29,
      34,
      43,
      57
    ],
    "labels": [
      1,
      2,
      43,
      44,
      75,
      76,
      77
    ],
    "v": [
      [
        1,
        0
      ],
      [
        -1,
        3
      ],
      [
        1,
        2
      ],
      [
        -1,
        5
      ],
      [
        0,
        1
      ],
      [
        1,
        1
      ],
      [
        -1,
        4
      ]
    ],
    "det": [
      -4,
      11
    ],
    "identities": 121,
    "rank": 29,
    "cols": 29,
    "counts": {
      "1": 11,
      "2": 11,
      "43": 4,
      "44": 4,
      "75": 17,
      "76": 4,
      "77": 4
    },
    "rare": 6
  },
  {
    "pts": [
      0,
      1,
      3,
      11,
      14,
      35,
      39,
      43,
      56,
      65,
      71
    ],
    "labels": [
      1,
      2,
      43,
      44,
      75,
      76,
      77
    ],
    "v": [
      [
        1,
        0
      ],
      [
        8,
        -3
      ],
      [
        4,
        -1
      ],
      [
        11,
        -4
      ],
      [
        15,
        -5
      ],
      [
        1,
        1
      ],
      [
        29,
        -11
      ]
    ],
    "det": [
      11,
      -4
    ],
    "identities": 121,
    "rank": 29,
    "cols": 29,
    "counts": {
      "1": 5,
      "2": 5,
      "43": 15,
      "44": 15,
      "75": 5,
      "76": 5,
      "77": 5
    },
    "rare": 5
  }
]
```

Soundness: for each class let d_ij denote its squared-distance matrix and g_ij=d_0i+d_0j−d_ij the doubled Gram matrix. Let H be the 2x2 principal block on indices 1,2, delta=det H. The certificate checks delta*g_ij = (g_i1,g_i2) adj(H) (g_j1,g_j2)^T for every i,j. Since g_11=2 and delta is positive for both roots, H is positive definite. Thus the entire g is positive semidefinite of rank two, and g/2 is a real Euclidean Gram matrix realizing every d_ij. All nonzero d_ij are positive and different labels have different residues, so each embedding realizes precisely seven squared distances. This proves actual real realizability of both patterns, not merely mod-729 consistency. No claim that the four normalized metrics are four inequivalent unlabelled similarity classes.

Uniqueness for a physical lift satisfying the earlier integral split chart and injective residue palette assumptions: pass to the completion of its discretely valued field. Hensel lift the simple root 75 of t²−3t+1; the derivative is nonzero modulo 3. The certified d values are integral there and have the prescribed residues. For the split chart set x0=y0=0 and x1=y1=1. Write s_i=g_1i=d_0i+1−d_1i. Choose x2 as the simple Hensel root of X²−s_2 X+d_02 having residue pts[2], and y2=s_2−x2. The two residues differ, so x2−y2 is a unit. For each i solve the linear system x_i+y_i=s_i, y2*x_i+x2*y_i=g_2i. It gives the prescribed residues x_i=pts[i], y_i=pts[i]^9. By the Gram identity and the invertible reference block, the resulting split pair products and mixed products equal d_0i and g_ij. Hence all metric equations hold exactly with the prescribed residues, including the normalized anchor label. This is a second integral solution of the same fixed-edge polynomial system.

If two integral normalized solutions with the same residue differ, choose a coordinate difference of least positive valuation m, divide the difference of the polynomial equations by a uniformizer to the m-th power and reduce. The quadratic terms have valuation at least 2m, so this gives a nonzero vector in the residue Jacobian kernel, impossible by rank 29. This proves uniqueness, independent of ramification. Consequently every physical lift in either class has exactly the displayed metric over the golden quadratic field, with t equal to one of the two real roots (A t=d_75, B t=d_76−1). Both frequency profiles have many rare labels. The conditional cardinality upper bound 11 is sharp for the class of configurations admitting the split chart in a suitable unramified extension: the exact constructions are integral there, with unit reference determinant and distinct nonzero residues. The exact point coordinates for the real embedding can be recovered directly from the positive 2x2 Gram block.

This does not extend the conditional specialization to arbitrary configurations. The exhaustive cap classification and valuation prerequisites are separate prior dependencies; no kernel certification is claimed for this ordinary exact arithmetic.

Reconciliation: live worker STATE updated 04:57:35Z and operations generation 3 through 06:27:35Z, checkpoint f8b51207450e4051d7ff3b6fe1cba5d32a2f4b9d. Legacy registry and fleet/orchestration guides read. Canonical f037840fc69ada94a90d522b0cc54112df458c38 and fork f08fa02323686f42bd1aec6edad3f5047c36c7a3: root file lookup 404 on both main refs, comparisons 745 commits each capped at 300 paths, no matching paths in returned page. W116 pinned five-file manifest and operations hold read, fork submission head exact 37d2b9048521ac00ac77a6b6ef202e8cb89cb3e8, competing PR 206831 changed-path inventory confirmed one covering parent. Individual archive bytes and fresh signed entries not rehashed/retrieved. Algebraic integer provider 47717898983 successful; specialization jobs 48134849516,48158284758,48167687532,48190538413,48190538104 still queued; foreground jobs 48229312910 and 48229312955 cancelled, no acceptance inferred. No duplicate submission or publication action.
