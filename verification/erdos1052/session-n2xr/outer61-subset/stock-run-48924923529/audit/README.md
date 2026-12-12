# Outer61 actual-fork replay verification support

Session: `sess-20261211-2304-n2xr`. This packet is read-only local verification support for run `48924923529`, job `150472963785`, worker `cef3d622e457234987c04b8fdce783efdab7878f`. It does not launch or restart a job and does not modify the source or active checker inputs. The actual replay result is pending.

## Exact actual-fork bindings

The replay must check `tharunekam/open-math-agents` commit `5dd8a0aba524b192d578bdd835a4765744977a53`, tree `05ca1320b99e68e147e58d29acb07ae4dd801ed0`, with sole canonical parent `3a940323db2da627117089ffd0895be86517d379`. Direct GitHub commit, root-tree, one-file compare and source readbacks are retained. The canonical tools tree is `83f9c965455be41ed173b8ee5ab2ce9eae341a31`; the catalogue blob is `9c9b1d20803851094031450fef9edfa7c1ff393a`.

The source remains exactly 457496 bytes, SHA256 `e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978`, Git blob `89999144a3303ebbb0bb440a00663fa657407a03`. The filled manifest is 3517 bytes, SHA256 `3a42b25870ee318ea9ba9746567875d64e4d09fbbc53e5ae6daa63bf899b4980`, Git blob `4f72aafcd30fe8fc4fac5a0e7aada8b1a6989b9b`.

`pins.json` freezes the source, manifest, actual workflow/driver, compiler, Mathlib, prerequisite and six critical trusted inputs. Its SHA256 is checked by `outer61_common.py`. All activated source/manifest/workflow/driver bytes were fetched at the exact worker and compared with these pins.

## Audited adaptation

The bounded ZIP reader, complete member-index verification, full stream hashing, official-verdict handling and safe diagnostic parser are retained from the reviewed and accepted initial run. The new gates require `verification_mode = submission_replay`, the exact actual tested commit/tree/repository, sole canonical parent, one regular proof addition, and identical `before-submission-binding.json`, `after-submission-binding.json` and receipt bindings. No synthetic staged commit can satisfy these identities.

The final review also checks direct immutable fork readbacks, verifies all other root objects remain canonical, and compares the replay source byte-for-byte with the accepted initial archive. The initial raw receipt must match SHA256 `895d63537fcf9c13f97f4286c6e53f27a200b0976596232b150372b3fe04463d` and report acceptance.

The diagnostics parser is unchanged. Guard insertion is reconstructed from the actual source and pinned canonical guard. The four-import source has 4500 lines, insertion after line 4, 127 inserted lines, correction threshold 131, and guard/nonce/axiom positions 4629/4630/4631. These positions must match the raw trace; the actual nonce is read and checked at completion. Warnings remain visible and do not alter the official verdict.

## Terminal procedure

The sole monitor will retain one original artifact ZIP, metadata, complete raw job log, completed run/job metadata and immutable worker readbacks under `stock-run-48924923529/`. Every member is authenticated before use. The original ZIP is preserved even if a size, space, receipt or proof gate fails.

Run these local scripts with the confirmed run directory and the already accepted initial archive:

```sh
python3 authenticate_actual_artifact.py RUN/artifact.zip RUN/artifact-metadata.json RUN/archive --binding RUN/run-binding.json > RUN/archive-authentication.json
python3 parse_stock_diagnostics.py RUN/archive --expected-source-sha256 e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978 > RUN/stock-parsed.json
python3 review_actual.py RUN --binding RUN/run-binding.json --initial-archive INITIAL/archive > RUN/independent-review.json
```

Only the unchanged official checker can accept the replay. No PR, merge or leaderboard credit is claimed by these scripts. The separately retained adaptation patches make every change from the accepted initial verifier reviewable.
