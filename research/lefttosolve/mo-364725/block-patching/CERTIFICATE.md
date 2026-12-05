# Two six-vertex tetrahedral blocks sharing a triangle

This thirteen-vertex example also satisfies W01's earlier three-dimensional theorem. Its two six-vertex bags have the running-intersection property and meet in three vertices. The certificate below gives the actual new tetrahedra and integral determinant for this instance. [W01's earlier result](https://github.com/tharunekam/math-work/blob/cd97f75976c0a8368f0ecf97e35b75cd25c3a37f/research/math-fleet/workers/w01/runs/20261203-9b970b7031c0-mo364725/general-phase3/finite/TETRAHEDRON-SUPPORT.md)

The thirteen-vertex input has 20 tetrahedra, 39 triangles, 31 edges and all 13 vertices. Its two top blocks meet in the full triangle {0,1,2}. Each block is the Alexander dual of a six-vertex path, so is integral-acyclic. Their union is acyclic by gluing along the triangle. A four-edge pendant path supplies the remaining vertices and preserves acyclicity. Each block has a connected graph of top simplices across shared triangles, and those top simplices use six vertices. Thus it cannot be split over blocks on at most five vertices with pairwise intersections on at most two vertices. Within either block the 10 old tetrahedra have no common vertex.

The original-mesh extension in [the shared-ridge construction](https://github.com/tharunekam/math-work/blob/004eac4955da80d5646c19fc41b30f2f9fc2a31e/research/math-fleet/workers/w112/gen2/CodimThreeBlockPatching.md) uses apex 0, keeps all 20 old tetrahedra and adds 200. Its 220 tetrahedra have the full two-skeleton on the original 13 vertices. The verifier reconstructs all facets from the two stated paths, checks all inclusions and constructs the exact signed integral top matrix on actual triangle rows avoiding vertex 0. These rows are coordinates on the cycle lattice of the full two-skeleton, as seen from the usual simplex cone basis. There are 212 signed singleton pivots. Exact Bareiss elimination on the remaining 8 by 8 matrix gives absolute determinant one. The same procedure separately checks each original six-vertex block. This supplies both the rank and integral index on the fixed original mesh.

The recorded command was `python3 codim3_example.py`, which exited 0. Its complete stdout follows.

```json
{
  "added_top_count": 200,
  "global_determinant_certificate": {
    "absolute_determinant": 1,
    "order": 220,
    "residual_order": 8,
    "unit_pivots": 212
  },
  "global_top_sha256": "3fd531fa66810cc55ad990bac7308b45874cd32b8cfe23b7aceff71c3ee48795",
  "local_determinant_certificates": [
    {
      "absolute_determinant": 1,
      "order": 10,
      "residual_order": 4,
      "unit_pivots": 6
    },
    {
      "absolute_determinant": 1,
      "order": 10,
      "residual_order": 4,
      "unit_pivots": 6
    }
  ],
  "new_face_vector": {
    "1": 13,
    "2": 78,
    "3": 286,
    "4": 220
  },
  "old_face_vector": {
    "1": 13,
    "2": 31,
    "3": 39,
    "4": 20
  },
  "old_top_count": 20
}
```
