# Exact artifacts and recovery

**Checkpoint note (December 2, 2026):** Every original text member of the 37-entry A070251 proof packet is present directly in `a070251/`, including the original full combined proof, all component proofs, original LICENSE and NOTICE, the complete official compatibility wrapper, original build assembler and historical logs. The original `REPRODUCE.md` is preserved as `REPRODUCE_ORIGINAL.md`. The separate handoff-specific `REPRODUCE.md` explains the successor workflow. For an independent exact remote integrity audit, see [CHECKPOINT_INTEGRITY.md](CHECKPOINT_INTEGRITY.md) and the pinned [PARENT_TREE_INDEX.json](PARENT_TREE_INDEX.json).

**Binary archive scope:** The original ZIP containers and paper PDF are *referenced*, not committed as binaries. The historical source snapshots, PDF builder and build receipt are now committed directly; see [SUPPLEMENTAL_ARCHIVE.md](SUPPLEMENTAL_ARCHIVE.md). This distinction does not affect the presence of the original Lean sources and verification text. The manuscript mathematical note, independent manuscript review, compliance registration assessment, and fractional search method are already committed as exact original text files. See the recovery table below for the source archives.

## Public immutable attachments

| Artifact | SHA-256 |
| --- | --- |
| [A070251-proof-packet.zip](https://github.com/user-attachments/files/35736001/A070251-proof-packet.zip) | f9418e336394e5df19b46f739b959cfb6983b97d5c06b62cccea63c604206130 |
| [A070251-complete-proofs.pdf](https://github.com/user-attachments/files/35737383/A070251-complete-proofs.pdf) | 540bc7cd583b9d87ee399b09a94263f92623921fb6f173731bd2fccde3c8638a |

Use python3 restore_artifacts.py from this directory (normal authorized GitHub access required). It verifies before saving/extracting and checks all 36 original manifest entries. If access is unavailable, stop that route; use the exact archived files from the user's Library if available.

## Additional preserved Library artifacts

| Original artifact | SHA-256 | Library file id |
| --- | --- | --- |
| A070251-proof-packet.zip (version 1) | f9418e336394e5df19b46f739b959cfb6983b97d5c06b62cccea63c604206130 | libfile_8a0e108bec988191b4bc9edd8efd7821 |
| A070251-complete-proofs.pdf | 540bc7cd583b9d87ee399b09a94263f92623921fb6f173731bd2fccde3c8638a | libfile_ac2d65f4ed6c8191bc7bea74963ddb45 |
| A070251-manuscript-source.zip | 479ef8ade7165109637f4216ca142a326834b20c6337d563165accaf739b6623 | libfile_cd8ad68ce0108191a4c83ca984ee7452 |
| A070251-compliance-audit.zip | a011bb9f018499bbd3ad07ef1553d93420658fb290c19edd37a372fafc1a412d | libfile_e5ed7aba97888191bec9c6644e443bf9 |
| Fractional-3n1-research-checkpoint.zip | ed41be5e8e69100348819581ff039ccff141f353128d9d08a4159bfdd431e8fe | libfile_cb23933db7908191a04f45d32eb29ee0 |
| A070251-review-request.md | 040f29b0dd765797e7f3a38044248c30f5d467018764e5aa7678c68cb5ee51d9 | libfile_c1352b7b96c48191a31c67484490ac94 |

The compliance archive includes exact audit policy notes, manual registration assessment, review record, integrity receipt and corrected state. Manuscript source archive contains reviewed mathematical note, review, build script and build receipt. Fractional archive contains exact derivation, source audit and historical three public snapshots. All 58 original text members are now committed directly; the Library retains the original container bytes. See [ARCHIVE_PAYLOAD_INDEX.json](ARCHIVE_PAYLOAD_INDEX.json) and run `python3 verify_archive_payload.py` for exact blob verification. HANDOFF_MANIFEST.json and PARENT_TREE_INDEX.json describe their historical snapshots, not this additive update. These are references, not claims that the binary archives are in Git.

Licensing: upstream Lean statement under Apache 2.0, copyright 2026 Guillaume Baud and Left to Solve contributors; preserve original license and NOTICE from full proof packet, https://github.com/lefttosolve2/open-math-agents/blob/36a1e5b04e2f550804d200ac54ec3d9ad97cba93/LICENSE and https://www.apache.org/licenses/LICENSE-2.0. Source quotations and attribution retain their original terms. No credentials or private personal data committed.
