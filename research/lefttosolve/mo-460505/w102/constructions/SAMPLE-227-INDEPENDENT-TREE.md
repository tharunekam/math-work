# Complete independent replay of the fixed two-host subtree

This is an exclusion inside the translation-invariant 2,187-point construction for MO 460505. It fixes the root in `sample-227-two-hosts.json` at commit `b64214ec2bc8459016e98b38bdd3a4be5cb333ce`. The independently verified alternative in `sample-227-alternate-two-host.json` belongs to a different subtree.

The verifier rebuilt every selected signed domain from the rooted one-factorization in the catalogue. The nine nodes contain 15,960 distinct placements counted within their respective domains. Eight are internal edges. Every one of the other 15,952 placements has a checked obstruction.

| Reason | Rejected placements |
|---|---:|
| A triangle closes under prescribed joins to at least 28 distinct points | 15,758 |
| Plane fragments force 28 points | 166 |
| Plane fragments or joins force 28 points after proving additional directions native | 21 |
| Three proved native directions are collinear in the projective space of directions | 6 |
| Two required vector hosts have an impossible intersection | 1 |
| Total | 15,952 |

The implementation uses JavaScript and Node's standard library. From this directory, run

```sh
node verify-sample-227-secondary.mjs
```

The program checks all 12 pinned input Git blobs. It constructs the prescribed joins itself from the catalogue and host assignments. The compact file `sample-227-secondary-certificates.json` gives seeds, overlaps and native-direction witnesses for the 194 cases that originally required the C++ plane or host checks. The replay supplies an obstruction for each of these cases without invoking the original C++ search or accepting its rejection flag as a proof.

## Geometric rules used in the replay

* The points are the vectors of `F₃⁷`. A prescribed pair difference fixes the vector sum of its geometric three-point line. Two points and that sum determine the third point.
* Every noncollinear triple in a hypothetical completion spans a 27-point plane. If two planes contain the same noncollinear triple, each contains its hull, and all three sets have size 27. Hence the planes coincide. Each fragment merge checks three shared points and proves their geometric noncollinearity from a prescribed pair. A translation preserving such a triple as a set preserves its geometric plane, so a verified nonzero period permits adjoining the translates of all currently known points.
* In this construction a nonnative direction belongs to a unique three-dimensional vector subspace which is a geometric plane. A vector-affine line in that direction is a geometrically noncollinear triple and spans a translate of that vector plane. Consequently, if a known fragment spans vector-affine dimension at least four, every vector-affine line of three points it contains must be native. The verifier recomputes that dimension and checks the three points. Each inference round uses only earlier rounds.
* The native projective directions form a cap. Three collinear native directions would generate an entire nine-point vector plane of dimension two using ordinary joins. Its geometric plane is invariant under translation by that subspace and is a vector plane of dimension three. Its three collinear native directions would contradict the local classification of the native directions in such a vector plane. The derivations and local classification are in [CAP-SECTIONS.md](CAP-SECTIONS.md) and [PROJECTIVE-TRIANGLE.md](PROJECTIVE-TRIANGLE.md).
* The last certificate reconstructs two nine-point vector supports. The first support has a coset containing a known noncollinear triple in the seed's plane. The plane contains zero and a point outside the support, which determines its three-dimensional vector host. That host intersects the second support in exactly three vector points. Directions of a long support are nonnative, including its omitted direction. If the omitted direction were native, all joins of its nine-point support would stay inside those nine points, contradicting the uniform 27-point noncollinear hull size. The intersection therefore contains a geometrically noncollinear triple. The two vector hosts must coincide, forcing the whole second support into the first host. The verifier exhibits the proper intersection which contradicts that containment.

The complete replay also passed negative tests for a repeated point in a shared triple and an omitted secondary certificate. The root existence theorem remains open. These finite certificates and their JavaScript replay are separate from the Lean proof of the general cardinality equivalence.
