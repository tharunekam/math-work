# Erdős 1052 H3 exact-commit handoff

This packet preserves parker-spec’s unchanged 139-line submission from PR #108944 and the raw recovery commit prepared by W04. The candidate has one parent and adds one file. The static lint and independent mathematical review passed. At packet creation, the official checker was running. The template's three verification fields require its actual terminal record.

| Git object | SHA-1 |
|---|---|
| Canonical parent | `b580ac3369b1bdf1d8c0606ac8365817d646aa72` |
| Added proof blob | `842159e2f3c82cd74ea028bdf4c43f8f0d5d7acf` |
| Resulting proofs subtree | `15571f3d74abecbeead20e819fb8cc44e430bac8` |
| Resulting root tree | `9879d24a131ea90c20462e3663897afcd31b7d2d` |
| Raw commit | `b83912ab83aefeb9ba89d40977a37cfcef6e4d66` |

Run `python3 restore_candidate.py /path/to/existing-clone` in the packet directory to reconstruct these four local objects. The clone must already have the canonical parent and its root and proofs trees. The script reads those parent trees, inserts the one proof blob, verifies every object ID, restores the exact raw commit bytes and checks the one-file delta. It performs local object writes only. It preserves the current checkout, index and refs. Repeating the restoration is safe.

The available GitHub connector can create exact blobs and trees. Its commit method accepts a message, a tree and parent IDs. The raw commit also encodes original author and committer identities, independent timestamps and time-zone offsets. The connector exposes no arguments for these fields and no raw-commit upload. A branch creation by SHA can use this commit once the object is already available to the remote. Publishing the locally restored object through authenticated Git transport preserves its SHA. The packet was prepared without remote writes.

The owner can complete the body template after the official verdict, actual axiom list, elapsed time and durable receipt become available. Reconfirm ownership, priority, canonical prerequisites and publication intent using the live worker record. Read the exact fork head and file back against the candidate before opening a PR, and retain the proof-author attribution and public lease state in the body.
