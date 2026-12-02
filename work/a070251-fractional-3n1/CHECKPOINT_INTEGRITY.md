# Exact remote integrity readback — December 2, 2026

This is a historical checkpoint of the dedicated private research branch, **not** new mathematical verification, main-branch acceptance, or a prize adjudication.

## Verified current project artifacts

- Repository: `tharunekam/math-work` (private)
- Branch: `handoff/a070251-fractional-3n1-20261202`
- Parent snapshot commit: `a6de70b260d837b248b6d9f1c390c016938f0639`
- Parent Git tree: `6e071bb8241dbd4ab47ede3b6429c425602d074a`
- Files under `work/a070251-fractional-3n1/` at parent snapshot: **59** (see `PARENT_TREE_INDEX.json`).
- The original public **A070251-proof-packet.zip** is 55,524 bytes, SHA-256 `f9418e336394e5df19b46f739b959cfb6983b97d5c06b62cccea63c604206130`. It contains 36 manifest-listed payloads plus the manifest itself.
- **ALL 36/36 original proof payloads match exact Git blob IDs** in this branch. Every file was compared with the original archive bytes using the canonical Git blob hash `SHA1("blob " + byte_count + "\\0" + bytes)`, with the original `REPRODUCE.md` correctly mapped to `REPRODUCE_ORIGINAL.md`. No mismatches.
- Original `MANIFEST.sha256` Git blob ID: `55ba9ce7656fdd505d52acfd0b598f294ff61ff4`; original manifest SHA-256: `a4afeb612b3747b3d4459871e5687f2b4f6d014e7c23c7e9f026fbdebb5773cf`.
- The complete combined `A070251.lean` is **18,378 bytes**, Git blob ID `1f8bb2ccacd85d7f776ac3f73f76eafae1f13e62`, SHA-256 `f04d82248c27f7294f0d877ec67094ab416e6cd1a225a9e991cd9a36a70b7682`, identical to the previously compiled certificate.
- Pinned Lean `4.33.1`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`; formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Earlier successful independent audit only used `propext`, `Classical.choice`, `Quot.sound`. Preserved upstream conjecture contains a `sorry` placeholder; the checked positive results do **not** depend on it.
- The old official checker locally accepted a **compatibility refutation** of the already-false original conjunction, NOT a new positive-result proof PR.
- Run `python3 verify_checkout.py` from this directory for local source integrity. This readback does not constitute a fresh Lean compilation; to claim one, run the pinned toolchain and record compiler exit code and actual axiom audit separately.

## Manuscript, compliance and fractional research

The exact independently reviewed final manuscript source and review are committed in `manuscript/`, matched to their original archive Git hashes. The original compliance receipt, registration assessment and issue record are in `compliance/`. The original fractional source audit, finite-state search derivation, unclaimed status and public prior-work references are in `fractional/`. The original source ZIPs are preserved separately in the user's ChatGPT Library, as documented in `ARTIFACTS.md`.

The ten **optional supplementary historical files** listed below are **not individual Git files in this snapshot**. A deterministic supplemental tarball was produced from the original library ZIPs and verified locally, SHA-256 `fd3f46594ba448c307454c909495e5dc2b2f7f958a33087da404459e5381c379`. They are *not claimed to be in this Git branch*; retrieve originals from the library ZIPs before relying on their exact content. Their substantive findings are already covered by `HANDOFF.md`, `compliance/manual-registration.md` and `fractional/SEARCH_PLAN.md`.

| Historical file in its source ZIP | Exact original SHA-256 |
|---|---|
| `compliance/README.md` | `0045e10bb1afff316c4188602a0158a8542a23dce4c9286161011d926a2d9a30` |
| `compliance/canonical-policy.md` | `f325d5855fef29123a4992cf2682d520f1aca48e60658160bba2955bf626e257` |
| `compliance/current-research-status.md` | `c9a94d5584883b7cd458d1aa94caf434a31ed8f983a15eb07669f820e57cb5c6` |
| `compliance/SHA256.json` | `cbd31eefd588a00d93c9f2333b5aba0240839400833430ebd1b23b3b05a475b1` |
| `manuscript/build_reportlab_pdf.py` | `a1d599d15289b8a4ec01daae24e3321380f21b08039815c02616f424771feb46` |
| `manuscript/build-receipt.json` | `06d8c58b3ddddccb72400ed272785ff31b631d1bac140d001369ec46735b74a8` |
| `manuscript/SHA256.json` | `bf37af2a2313f3954020b4285eb847baf05a5264fcc4a391510a0341ca4d7a24` |
| `fractional/original/source-snapshots/fractional-brief.txt` | `089fc24205b4b01d22f6627b5357bdaee79bbb2422243c1f5989626b0a9f6dc9` |
| `fractional/original/source-snapshots/fractional-board.txt` | `a0b3caaf18396c2fa4ea9d6c218080d6f00e68d1e25df11dcdf7a5b922e2bdc1` |
| `fractional/original/source-snapshots/fractional-detail.txt` | `556e41cfe2a2ee7922d27c3a019dde16805994c6ceb4f612ddcbdccd5cce71e0` |

## Upstream acceptance — factual status

At the latest authenticated issue read in this checkpoint, [lefttosolve2/open-math-agents issue #182985](https://github.com/lefttosolve2/open-math-agents/issues/182985) was `open`, with **0** comments, last updated `2026-12-02T10:30:28Z`. The public complete proof ZIP and five-page PDF remained attached. The repo's registered target is still the already-refuted conjunction; correct registration/correction of the four positive groups is needed before a matching proof PR and canonical merge. **Do not create invalid IDs, duplicate the issue, or claim acceptance.**

The fractional `arxiv-2006.11634` candidate remains **unreserved and unsolved**. Shared control contents were unavailable at the prior checkpoint despite ref reads. This private handoff branch provides no ownership or proof-search authorization. The earlier MO503885 PR #179759 is another session's active concern; an attempted latest metadata fetch failed with GitHub 422 "too many files changed", so its current state is *not verified* here.

## Successor's shortest safe path

1. Clone/checkout this branch, read `START_HERE.md` and the entire `HANDOFF.md`.
2. Run `python3 verify_checkout.py`; independently replay Lean against pinned dependencies if the toolchain/runtime is available.
3. Fresh-read canonical repository rules and issue #182985; proceed with statement registration only through an explicit recognized route.
4. Fresh-read shared ownership CONTROL using original project protocol, with safe CAS, before taking any other session's target; do not use old/expired fences or bypass rate controls.
5. Get exact positive statements registered, produce matching proof files, run unchanged official CI, open legitimate PR, resolve review, **verify actual upstream merge and catalogue recognition**.
6. Independently reserve and fully solve the next genuine open problem. Preserve complete mathematical evidence and proof hashes; separate prize publication/adjudication from GitHub merges.

The user's target is full proof, accepted PR and actual merge. Until that happens, remain precise: **local mathematical proof and public review complete; upstream positive acceptance pending**.
