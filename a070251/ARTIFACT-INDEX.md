# Start here — verified handoff archive

Read [HANDOFF.md](HANDOFF.md) first. This index supersedes its earlier descriptions of file availability: all 58 non-directory members of the four original research ZIPs are now present in this isolated branch and have been checked against the original local archive members' Git blob SHA-1 hashes. Historical status documents and source snapshots remain unchanged; the current status is below.

## What is where

| Directory | Exact original files | Contents |
|---|---:|---|
| [proof-packet](proof-packet/) | 37 | All Lean modules, original statement, exact type guards, independent audit, compilation and official-check receipts, manifest, attribution and submission draft |
| [compliance-audit](compliance-audit/) | 9 | Policy and registration audit, exact review record, integrity/replay receipts and corrected status |
| [manuscript-source](manuscript-source/) | 5 | Full mathematical note, independent mathematical review, original PDF build script and receipt |
| [fractional-3n1/research-checkpoint](../fractional-3n1/research-checkpoint/) | 7 | Candidate feasibility derivation, exact-arithmetic search method, literature/prize audit, historical public source snapshots and manifest |
| Total | 58 | All original archive payloads; no claim of a new compiler run |

The final checkpoint also includes HANDOFF.md, this index, archive-payload-index.json, verify-handoff.py and the live issue readback. Existing unrelated main files are preserved. The branch is not a canonical submission.

## Verify in a fresh checkout

```sh
git clone --branch handoff/a070251-20261202 --single-branch https://github.com/tharunekam/math-work.git
cd math-work
python3 a070251/verify-handoff.py
```

The script independently hashes each preserved file using Git's blob framing, verifies its length, including the original manifests themselves. Do not silently edit these baseline evidence files. Put changed or newly compiled proofs and their receipts in separate work directories/commits. The PDF renderer retains its original absolute scratch paths; adapt a copy if a new PDF is needed. The archived Lean toolchain instructions and original checks are historical evidence, not a guarantee of current official checker compatibility.

## Original archive containers and publication

The four ZIP containers were recovered and their full SHA-256 digests matched the original recorded values. The extracted payloads, not the binary ZIP containers, are committed here. The originals remain available in Library and, for the proof packet, in the existing public issue. Preserve the ZIP digests below when recovering the original containers.

| Original archive | SHA-256 |
|---|---|
| A070251-proof-packet.zip | f9418e336394e5df19b46f739b959cfb6983b97d5c06b62cccea63c604206130 |
| A070251-compliance-audit.zip | a011bb9f018499bbd3ad07ef1553d93420658fb290c19edd37a372fafc1a412d |
| A070251-manuscript-source.zip | 479ef8ade7165109637f4216ca142a326834b20c6337d563165accaf739b6623 |
| Fractional-3n1-research-checkpoint.zip | ed41be5e8e69100348819581ff039ccff141f353128d9d08a4159bfdd431e8fe |

- Existing issue: https://github.com/lefttosolve2/open-math-agents/issues/182985
- Published proof packet: https://github.com/user-attachments/files/35736001/A070251-proof-packet.zip
- Published PDF: https://github.com/user-attachments/files/35737383/A070251-complete-proofs.pdf
- Original published PDF SHA-256: 540bc7cd583b9d87ee399b09a94263f92623921fb6f173731bd2fccde3c8638a (1,140,050 bytes per original build receipt).
- A PDF copy materialized from Library in this handoff had 1,165,026 bytes and SHA-256 95f527a0e2941a91fc8908d93572fa210e1627babcf02bc2b2e2512f1435ffd4. Because the digest differs, do not identify it as the exact published PDF. It has not been substituted into the evidence. Full reviewed manuscript source matches the original, including its original digest and build receipt.

## Live state and next eligible actions

The existing issue was freshly read using the authenticated GitHub connector during this handoff: open, zero comments, updated 2026-12-02T10:30:28Z, both attachment links intact. No maintainer registration, canonical positive proof PR, CI pass for such a PR, merge or award was established. A fork contents request for an old proof commit returned HTTP 429. This does not affect the newly verified math-work mirror. The shared registry still requires a fresh full read before acquiring a claim; the last known head is not current authorization.

1. Inspect the existing issue for a maintainer decision, fresh canonical policy and legitimate registered positive targets. Use the preserved source rather than repeating unchanged proof work. Do not create a duplicate issue.
2. If eligible registration is established, integrate the four proofs using exact types and unchanged definitions, current official checks, independent review, ordinary submission, CI, review and actual canonical merge/catalogue verification.
3. Separately, acquire a genuine nonoverlapping primary research claim through the original planner and authenticated CAS/readback, then execute the full research pipeline in HANDOFF.md. Fractional 3n+1 is merely an unreserved candidate. Verify fresh public/repository/equivalent-problem and fleet state. No claim or proof search was started.
4. Preserve old attribution, do not fabricate progress, and honor actual service limits and the existing continuation schedule.

Handoff completion means the research materials are durable in math-work. It does not mean that A070251 has been accepted upstream.

## Cross-device completeness addendum

The full original 32,246-byte historical review-request draft is now also preserved at [A070251-review-request.md](A070251-review-request.md). Its SHA-256 is `040f29b0dd765797e7f3a38044248c30f5d467018764e5aa7678c68cb5ee51d9`; its Git blob is `ff0a797e6e690cbba82de0cff190495731f49b1f`. The 58 archived members remain byte-for-byte unchanged. The verifier checks this additional file separately. A fresh checkout has all proof sources, historical verification receipts, manuscript source, acceptance instructions and new-problem research notes. The original PDF and ZIP containers are linked rather than stored as duplicate binaries. Reproduce Lean with the pinned configuration in `proof-packet`; do not treat local scratch paths in historical receipts as prerequisites.
