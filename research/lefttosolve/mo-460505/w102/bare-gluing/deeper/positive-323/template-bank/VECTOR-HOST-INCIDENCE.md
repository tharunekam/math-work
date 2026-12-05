# Vector hosts and nonvector fragments in specimen 323

Let F be a certified coplanar subset with affine rank above three. Its generated geometric plane cannot be a coset of a three-dimensional vector subspace. For any prospective vector plane H and any three distinct points x,y,z in F with y−x and z−x in H, the three points must be collinear. Otherwise the generated 27-point geometric plane of the triple would equal both x+H and the plane containing F. The local signed table must therefore satisfy D(y−x)=D(z−x)=D(z−y)=x+y+z. The rule includes triples that lie on an ordinary affine ternary line. Combining requirements from different fragments can eliminate H before its local line orientations have been chosen.

The physical archive 27d71686a8c7c40ce77423c6799938c838ef7419 contains 3,481 verified coplanar fragments of affine rank exceeding three. Of these, 3,479 have direct reconstruction by compulsory joins and two use independently certified nine-point plane intersections. The source verifier is e1dd107fb0e35fb6615e1d03107dbfca6f120e08. The simultaneous pass finds 46,335 physical triples and 109,873 distinct conditional signed equations. It checks all 121 projective planes through each required line support and all local signed partitions. The three new unary conditions completing the 129-nonshort corpus are ff7573960a7f54fc191e23540d553523f9579f42.

Across the 36 original long-line supports of bare specimen 323, this pass retains 116,904 signed placements. Combining it with the 39,816 former exclusions leaves 116,888 signed placements out of 167,076. Including the independently verified 120,375-cell forbidden-sum mask leaves 112,722. All 36 original orbit domains remain nonempty. The physical crosswalk with exact masks is 9056973c72fbf9316c03f9ea6751f177f00fee3b. Newer Bose-plane and pencil restrictions are recorded independently.

Across 235 previously unresolved early values of D(1446), the same rule permits 354,950 signed placements in total. Each of these values has at least one placement. The new support when the signed sum is 410 is disjoint from all 36 rooted supports. Of the first 64 of its 1,120 signed host candidates, 40 passed the original checker and 20 of those 40 fail the physically replayed incidence rule. The full initial 64-case receipt is afab4ed74cfdfbc92533a98efbd69c5f27551f53. These tests are necessary conditions in one finite translation construction.

## Replay

Use source deb5d65bd824cda76b99eaa8de9f9d95aa231664. Decode the 3,481-row fragment archive into a JSON array. The SHA-256 of its compact representation is ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad. The arithmetic kernel is stabilized-hulls.mjs from d53217b0496584984263ae3d125fccd36de61de1. The initial local support classification and canonical checker are at b64214ec2bc8459016e98b38bdd3a4be5cb333ce.

```sh
node nonvector-vector-hosts.mjs stabilized-hulls.mjs direct-census.json planes-complete.json \
  merged-unary-obstructions.json bare-unconditional-merged-planes.json nonvector-physical-rows.json \
  early-512-affine-periods.json forced-hosts-early-512.json early-forced-host-geometries.json \
  model-hosts-3481.json required-fragment-line-sums.json native-signed-3481.jsonl
```

The compressed complete result is 90232b763e297643b43f718e67a846b0b99386f4. Its physical witness table records the fragment and three point indices for each conditional equation. The compact expanded witness table has SHA-256 8c4da9601300d6e8955960bd3ab6096b54eeca28cb1dd8542a5da05194462d46.
