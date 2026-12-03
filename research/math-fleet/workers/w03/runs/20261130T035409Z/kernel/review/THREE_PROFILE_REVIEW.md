# Independent review of the third fixed helper profile

**PASS for the exact runtime/request packet below.** The addition is confined to one fixed partition-contribution statement contract. The reviewer identified no weakened source, guard, ownership, environment, axiom, or finalization boundary. This approval concerns preparation for an actual run; it is not a compiler result.

## Exact identities

| Item | SHA256 |
| --- | --- |
| Runner | `d79e81199f7e4d5c4fd2593e42b7a6a5dd229459a742e18993cf65f29c803759` |
| Workflow | `5210af560eaf4d5cab396e1707452cc9b6dd24f2e10ecb3d69d723820ac30859` |
| Materialized request | `b09293e7714ca202a61b0b2fa88464037b8e9ac4dd9bb4d61212e26f6b3408b9` |
| Packet manifest | `ea0827dd06e4d8fff8576c306fdbfbe0b9d6a2647c1bc10cbf8b7f9c44125411` |
| Reviewed Lean source | `572d07c0e9fab5196f0560efb17b1e2fa278637453d488216a417016beb27a0c` |
| Fixed original guard | `c17c994d75a6262a13e035bd315cbbdbd9e019e205cc71285e0c164b6b6355b2` |

The request pins the immutable source commit `b8c823f7dd65c71dedaedf9b90aa5f4abb2044c9` in `tharunekam/open-math-agents`. Its source and guard paths are the exact reviewed paths under `research/math-fleet/workers/w03/runs/20261130T035409Z/integrality/partition-contribution/`. The independent ordinary-proof and statement review is `lean-integrality/partition-contribution/independent_review/PARTITION_CONTRIBUTION_REVIEW.md`, SHA256 `88e4e882d234e6dce388fb107793f60fc9b738b2dfa0e94973ab0732338b27f7`.

## Verified delta and gates

The reviewer compared the actual candidate files, rather than relying on the supplied diff. Removing the one new entry from `PROFILES` and the changed module docstring makes the complete Python AST identical to the previously approved runner `5a4a1371d0f57ca742e47b6f209bf825df527e7d3491f7158a830866739f422f`. The only other textual change is the count in a comment. The workflow is byte-identical to the approved two-profile workflow. All eight entries of the final manifest have independently verified SHA256, Git blob, and byte-length identities.

The new profile fixes the helper path, guard path, both guard hashes, three source theorem names, three named-guard theorem names, and a distinct policy identity. Requests cannot mix fields among profiles or introduce another profile. The exact raw guard determines the unique compilation profile, and its request-bound byte identity is checked before starting a compiler process. Both accepted old helpers retain their exact verification keys, compiled input, and named guard bytes.

The new verification key is `b706763893197744bd47802eebbd5bd1d46d4041d56750fffab7717774679250`. The compiled input SHA256 is `b8a9d80912e7eaf47b869c07b21104cd33a4f5485c1c85d0e4fc5ebf5b57d32e`; the named guard SHA256 is `e804b7c45cf10d86e8b011424d99c790ece790065271abc361850592e0b7f884`. These identities were recomputed from the final valid request and the exact reviewed local source/guard bytes. The template with a non-commit placeholder is rejected; the executable request has the real immutable commit pin.

The reviewer ran the six focused methods recorded in `THREE_PROFILE_CHECK_RESULT.json`; all passed. They cover preservation of both actual accepted helper identities, the new exact profile and invalid template, mixing in all six directions, wrong guards rejected before `Popen`, and each of the six required new axiom reports. Foreign-profile reports cannot certify the new helper. These tests use explicitly synthetic metadata/logs to exercise failure handling. They do not compile Lean and are not mathematical evidence.

All unchanged protections continue to apply: w03-only push/ref and one-commit event checks, request-commit path confinement, fixed source repository, immutable source/guard identities, fixed compiler and package pins, the exact original guard, complete invocation and compiled-byte binding, six exact axiom identities, zero exit without timeout, and no axioms outside `propext`, `Classical.choice`, and `Quot.sound`. The existing contents-read permission, pinned actions, credential filtering, and branch-local pre-proof cache policy are unchanged. Public pinned mathematical dependency identifiers are runtime provenance; they are not destinations for project publication.

## Limits

The runtime remains a verifier for reviewed sources, not an adversarial Lean sandbox. This review made no remote changes and did not rerun accepted helpers. The actual hosted execution must still verify the immutable checkout bytes, environment, original guard, compiler exit, and all six axiom reports. Even a successful run would establish only the three helper declarations. Full integrality, nonnegativity, and catalog acceptance remain false in this packet.
