# Registered 3761 packet: one-byte documentation repair

Recovery session `sess-20261210-0029-91b7` owns the publication repair under verified claim commit `d38ed98c32451e7542b6d07b091bd6aca41b568e`. The original mathematical work and two submission commits remain attributed to `sess-20261209-0448-fc75c0`.

## Original acceptance

The official [run 48235563787, job 148069657992](https://github.com/tharunekam/math-work/actions/runs/48235563787/job/148069657992) accepted both exact original files. Their raw JSON verdicts, lint results, source snapshots, original commit objects, and checker-tree record are preserved under `original/`. The original child was accepted with one secondary-module-docstring warning; neither receipt is relabeled as a verdict for the edited source.

The downloaded [artifact 16293108659](https://github.com/tharunekam/math-work/actions/runs/48235563787/artifacts/16293108659) is preserved byte for byte in `original-artifact.zip`. Its independently computed SHA-256 is `5ee9715e7761a75a17eb1869e9cb31776b22618a5e160ae501ecd76ddeafda36` and its size is 136,628 bytes, exactly matching the hosted artifact metadata.

The original ordered chain is:

1. Base `0279d7b5dd3bbb3d2fe01f4ae202e7db91d91124`.
2. Reduction `956f0f461d4df8a463161db77d5fb02514c1725a`.
3. Child proof `b70497767a5cbfe490dce56862b512ce989eceb9`.

The actual submission identities come from `file-N/commit.txt`, `parent.txt`, and the independently rehashed `commit-object.txt`. The artifact's `source-commit.txt` records the research/workflow head `8ca2c10b4d72aaf2f510f8f4c28ff426a248e067`; it is not either submission commit.

## Exact edit and clean source tree

`clean/` contains the two sources under their original `reductions/` and `proofs/` paths. The reduction is byte-identical to the accepted original. At child line 939, the secondary comment opener changes from `/-!` to `/-`. The only removed byte is hexadecimal `21` at zero-based offset 44,240. Every other source byte is identical, including every import, declaration, proof term, and attribution. The primary module documentation remains intact.

| File | Clean bytes | Clean SHA-256 | Clean Git blob |
| --- | ---: | --- | --- |
| Reduction | 2,089 | `7a5abe43709f27b1b2207576086399f2a11eddefefb4411d4571fbe3d8195f7e` | `71835d077375974bd35f302d4e8a326c39a1df51` |
| H1 proof | 458,232 | `b43de9cc7fa4dd39f4eb66678dec6e39141a9ff397f47750a20696d214931b5b` | `ce148994dc7fcfaaf7ed243cd801260339541ab4` |

The original child SHA-256 is `1e6323f8f5080ef62718e39262877578e1db3c1b7c2fe2f13e3c91aafe1fdf01`, Git blob `c67116797aace5597e9906d25411923e2f2bee39`. `comment-only.patch` shows the entire change. `preflight.json` binds both source identities, exact targets, accepted original verdicts, and the SHA-256 of every original artifact member.

## Replay and remaining gate

Run from the math-work repository root:

```sh
python verification/erdos1052/registered-3761/session-91b7/preflight.py
```

This standard-library-only replay verifies the ZIP digest and CRCs, checks every extracted member byte for byte, rehashes both original Git commit objects and both Lean blobs, checks the original successful verdicts, and regenerates the isolated clean source pair and deterministic preflight report. It performs no Git operation and does not run Lean.

The original stock checker was pinned at `tools/check.sh` blob `811104a5e4640936c6756b6af84cebb84c13f9bc`; its recorded tools tree predates `tools/oma_guard.lean`. Root owns rebasing the clean pair onto current canonical main and running the complete current stock checker with its current guard unchanged. Fresh stock acceptance of the edited child remains pending. No workflow or checker has been changed here.

The finite cofactor-prime exclusion and all hypotheses remain unchanged. The new reduction's second hypothesis, a uniform upper bound for proper cofactors whose prime divisors exceed 4096, remains open.
