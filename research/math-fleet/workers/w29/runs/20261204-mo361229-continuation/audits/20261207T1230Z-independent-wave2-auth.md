# Independent wave-two authenticity and canonical gate audit

Scope: support-only readback, December 7, 2026. No publishing or lease changes. The designated owner remains lts-dec05-finish-0541, generation 9. Read live CONTROL revision 4229 (blob 2389eb18a2fc96cb4f673cd1ed6c7b0275e675d6), expiry 13:34:11Z; live W29 STATE blob 8a91ec0a33cf003754ec4187ad6b57240ed4ec0d, checkpoint aff028322857d8abac349327846660ec7e043b21.

## Independent authentication

Read the exact 5,803-byte archived response at bcf0c4a81fea1a687ee616122e04281b1c3e1fbb, path audits/20261207T1156Z-wave-two-queued/wave-two-signed-original-response.json relative to the run. Its Git blob is 9a69ee546dc0d758af7c654ecc25fc4220779fc2.

Recomputed SHA-256 of raw bytes: 16bb73d38e2c2872158c4a2ee4ab722be09718fd34b387b6cc8cfd4af22e816f.
Recomputed manifest SHA-256: 148db533dbc1ad0eda3aedf18d079aeff9432f768a8977a97e5e21ede025eacb.
SHA-256 of decoded binary SSHSIG: b11c2e1630c19be6dc4deddb161fd4fee8a57c59baa58122de302a47a1fa5868.
SHA-256 of armored text (not the ledger digest): 119a64708b8ae3eb501e5ec0625f338096974360829a63c94100dd9144cadebd.

Independently verified RSA PKCS#1 v1.5 SHA-512 signatures of **both** signed manifests (wave 1 and wave 2), using an integer-arithmetic implementation of SHA-256, SHA-512 and modular exponentiation in JavaScript. Standard SHA-256 and SHA-512 abc known-answer tests passed first. Parsed SSHSIG version 1, namespace lefttosolve-submit, hash sha512, RSA signature algorithm rsa-sha2-512, with no trailing fields. RSA verification compares the entire encoded message against 0001 || FF padding || 00 || SHA-512 DigestInfo, not just its digest suffix.

Both embedded public keys were byte-identical and the independently computed fingerprint was SHA256:BPZ5tShDqMW9LvLWz0IW851Kb0ov3jOdU8JFh5Et+Mc, matching the earlier externally authenticated key recorded at b1b411a0e1a374fc548413a747bff0099aaefa7d. No new external key-directory query was possible or needed to compare these archived envelopes.

Every one of sequences 59678 through 59683 matched its manifest path, source Git blob and SHA-256. Every receipt's sigDigest equals the decoded binary SSHSIG SHA-256. Recomputed every ledger entryHash (all six matched), using SHA-256 of the following exact space-separated ASCII fields, with no trailing newline:

    r1 seq receivedAt handle path gitBlob sha256 submission sigDigest prevHash

All six previous-hash links matched. Initial preceding hash: 7c9d2297167c0a99526796a60403b6bf95227a5bd9130a5aa1dddeeba1a75ee2. Terminal hash: 4661adbcf9e29939923f2d0384d4f2265fb42b7d4f436917c8074b3c458e55a2, equal to the following receipt's prevHash in the archived reconciliation. These are archived boundary anchors, not fresh independently retrieved adjacent public rows.

To reproduce with stock tools: extract the manifest and signature strings without modifying their bytes from both archived JSON files, decode the public SSH key string in the SSHSIG binary, verify its fingerprint against the wave-one audit, write an allowed-signers line with principal tharunekam and the resulting ssh-rsa key, and run ssh-keygen -Y verify -f allowed_signers -I tharunekam -n lefttosolve-submit -s manifest.sig < manifest. For each receipt, recompute the above SHA-256 line and compare against entryHash, and verify the binary signature digest, manifest triple and contiguous previous hashes.

## Current canonical gate

Read upstream main f3d9fe87a52ced8cdea062c2e1f9ffda7214fc4b (commit time 12:24:38Z). Compared to 3d6beda48a53c3194e073da127641b120e2efb7a: 243 ahead, zero behind, 163 changed-path entries, no mo-361229 path. Direct immutable fetches for each of the six wave-two paths returned HTTP 404. The characteristic-zero reduction required by wave three, reductions/mo-361229.R1.H3.R1.lean (expected 9119c4f9e46cf47f0d025eb5d31c5db25b094e85), is therefore still absent at that head.

Public endpoint https://lefttosolve.com/api/submissions/df2bf25049e9c7ba2a682fb0 and problem page were unavailable through direct web readback. The archived receipt establishes six signed accepted intake rows, with queued state at the archived observation, not present-day checker acceptance or landing. Do not infer a later state from this readback. Do not duplicate the submission or release waves 3/4 while their actual canonical prerequisites are absent.

This audit is independent cryptographic corroboration, not a new Lean compile, signed submission, external PR, or change to the active worker's files.