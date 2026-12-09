# Fixed geometric and physical witnesses for the 11,607-family boundary

Starting with the empty family, `certificate.json` determines the four representative lists and all their physical twelve-color words. It contains 263,201 bytes including the final newline. Every numerical candidate and sorted target is regenerated. Three incidence refinements replace the search over tied row permutations with a mixed-radix witness. Each ordinary block color is the recorded rank among its currently permissible labels. The twelve spokes are fixed. No reconstructed representative bank is loaded from an archive.

| Boundary | Models | Colored blocks | Intersecting block pairs |
| --- | ---: | ---: | ---: |
| All six large blocks | 4,823 | 285,357 | 2,721,128 |
| Four-point seventh block crossing six triples | 455 | 27,755 | 271,469 |
| Eight triples | 5,519 | 342,178 | 3,371,047 |
| Nine triples without three disjoint blocks | 810 | 48,600 | 474,137 |
| Total | 11,607 | 703,890 | 6,837,781 |

`E19V3Contract.lean` is 436909 UTF-8 bytes, SHA-256 `d11a1549e8851cec1837db9aeebac9860b25a3b017679798666daa52b54c3918`. It includes the original geometry-to-mask transport, four finite palette obligations, representative regularity through all required stages, and the closed rank-six physical target. `E19V3FixedCoverage.lift_visit` takes an original legal extension and an orbit-invariant numerical eligibility test. `seventh`, `keep_ninth_parent`, `ninth`, and `paint` expose the corresponding special-purpose bank operations. The universal geometric classification of higher ranks is the companion V3 reduction.

```sh
node replay.mjs certificate.json verified.json
cmp receipt.json verified.json
node render.mjs /path/to/pinned-prospective-H1.lean . built.lean
cmp E19V3Contract.lean built.lean
```

The reference for rendering is the earlier prospective H1 at working revision `a0352dd9`, SHA-256 `35a541dec205c6fb00827448554009e227d09626be0694b5a3bee834a4a94d79`. Each native job uses Lean 4.33.1, the formal-conjectures Mathlib pin, the 1,800-second stock limit, and an axiom audit. The JSON receipt records the independent numerical replay.
