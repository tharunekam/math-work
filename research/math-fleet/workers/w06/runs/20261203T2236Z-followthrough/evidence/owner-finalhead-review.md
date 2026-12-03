# MO 485909 publication-head checker review

**No workflow correction is needed.** The pushed workflow and all of its inputs at research commit `e9eb7c0eb5fd1a7b174b4b9e6e391634a5e9c6d8` match the reviewed files. The job fetches the research repository by its triggering SHA and reconstructs the statement and proof in that order. The cold-cache branch downloads the hash-pinned Lean release and checks out the pinned formal-conjectures revision. It checks mathlib's manifest revision before import hydration and mathlib's actual checkout revision afterward. The prior cold-cache ordering defect is fixed.

| Object | Commit | Reconstructed root tree |
| --- | --- | --- |
| Upstream base | `37eb90517bc40d91aab4112d53f71fa90b2eed4e` | Parent of the statement |
| Statement | `a55c1f538e11fb2bc6715b4f2e68fd67f8710dea` | `034741a73add808827ad1d3a06d90f8e802a6310` |
| Proof | `9f81f3dcff6dc3a1d520c0809c51ea97ff6689d5` | `d33cc2c23d9813dcc5468dd3248c36192f5706a5` |

In an isolated Git object database, the bundle verified against the real base. Its SHA-256 is `0b2b898a6d2fe6bcb6652cf5b55b148e131cad2c615c4e829f18e1dda449eca8`. The raw commit bodies, single-parent links, reconstructed trees and one-file additions all match `PREPARATION.json` and the manifest. The complete final diff adds only the statement and proof, each as `100644`. Their SHA-256 digests match the historical official acceptance, respectively `1892f3db049a26fce19a8ad73629a66e8f765e40f0faa23653a98b4b96e6d9cd` and `bd1919e844db344c72c4aa83a86deedcd66d4cee4c2c206b7392c433757a16eb`.

Both candidate commits retain upstream's tools tree `7e418afaec07b4eb3fbd133b402268d22bed642c` and data tree `aec07a153dc3cad64bddac60b64af57a3fb79aff`. The upstream linter and official checker match the previously accepted SHA-256 pins. The new workflow checks the statement on its exact commit and the proof on the final tip. Its YAML parses and its runner passes Bash syntax validation. This review covered preparation and identity. A fresh official verdict comes from the owner's Actions run.
