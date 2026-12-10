# Named odd-multiplier checker repair

Session `sess-20261210-0029-91b7` owns the verified ledger claim at `6a53595beb4226821b4cf438b3a844dd99d99ad9`.

## Observed failure and source identity

Run 48223672123, job 148029914318, failed before the first invocation of the stock checker. The reduction passed its committed Git blob and filtered `git hash-object` checks, then failed the raw SHA-256 check after an MSYS Git checkout. The official source pins are correct. Independent retrieval and hashing of both Git blobs reproduced every expected digest.

| Source | Bytes | Git blob | SHA-256 |
| --- | ---: | --- | --- |
| Reduction | 3,015 | `eb7a392185dd8bc0fac9ebd6f2108fc209096e52` | `5f184c88778fab03715bf7a236194b8a49f11350a1d6acbb6ba445a9546f85bb` |
| Warning-cleaned child | 118,732 | `6327820f6f6e424e8b5b9cb9d2b104f330d5d4eb` | `f116b82e9e90e0c8e3616f55f580397c856f351ce3f456323315c37357f71b20` |

The original artifact was independently downloaded. Its 7,296 bytes match GitHub's SHA-256 `420972be2f0a2f24fa56163d26cb4cd9baa3a81889f7ef18568eb249107ff682`. It contains the request, checker tree, platform/version evidence and first parent, but the failure occurred before the script archived the worktree source. The original transformed worktree bytes therefore cannot be recovered from this artifact.

A real temporary Git repository reproduces the exact combination of a passing filtered Git hash and failing raw checksum when `core.autocrlf=true`. The reproduced reduction has 3,065 bytes and raw SHA-256 `ab1d71456dc45a10ab5fede0ab31d9e0cd7c3e066c43621acd87489dacb68a2b`. This demonstrates the checkout-conversion failure mechanism. The specific MSYS configuration responsible for the historical run was not logged.

[Original job](https://github.com/tharunekam/math-work/actions/runs/48223672123/job/148029914318) · [Original artifact](https://github.com/tharunekam/math-work/actions/runs/48223672123/artifacts/16304442798)

## Staged production change

`check.sh` applies repository-local `core.autocrlf=false` and `core.eol=lf`. It first requires the checkout to be clean, restores indexed bytes under that policy, refreshes their cached stat information, and then performs the existing consecutive-commit checks. `git hash-object --no-filters` binds the raw source bytes before the existing SHA-256 gate. The two source pins and all theorem, import, target and accepted-verdict checks are retained.

The five tools were independently audited at canonical base `c6e778012e2186c25834ce22e746123c19c5e7f2`. Its stock checker includes the trusted statement guard. Root subsequently selected `f96af06f28f54162e908429948d0663e4311a846` and confirmed identical pins; an independent raw-source read confirms the stock script at that new base is identical. `request-additions.json` supplies a mandatory five-file `checker_blobs` map. The staged code binds each entry to both the committed blob and actual file bytes and writes `checker-pins.json`. The required map includes `tools/oma_guard.lean`; omitting it fails validation. The complete earlier five-file Git-object audit is recorded in `current-checker-pins.json`.

The production script SHA-256 is `4a6a4c5280e9e589bdf8031397cb9cdff4b83d5e3ad71d3e73ba430082ab4928`. Root must merge `request-additions.json` into the fresh request alongside the new consecutive source commit IDs. The workflow already triggers on that request path.

## Executed checks

`python3 -I verify_checkout_bytes.py` runs the actual staged checkout and source-validation shell fragments against exact source bytes. The receipt `checkout-byte-checks.json` records all commands and outputs.

- Reproduced the historical filtered-hash/raw-SHA discrepancy with CRLF checkout conversion.
- Passed both source preflights with the repaired byte policy, then repeated them successfully as a retry.
- Rejected an incorrect Git blob pin and an incorrect SHA-256 pin.
- Rejected later checkout conversion at the unfiltered Git hash gate.
- Accepted the complete checker-pin fixture and rejected a missing statement guard and modified guard bytes.
- Rejected a dirty preexisting checkout before restoring indexed bytes.
- Passed `bash -n check.sh`.

The full official two-file Lean check is still required on the freshly published source commits. These checks cover byte restoration, pin validation and shell syntax. The original mathematical files are unchanged.

The final production bytes exactly match the completed successful regression receipt. A full final regression rerun passed after temporary workspace exhaustion was resolved. Only reproducible fetched-text intermediates in this repair directory were deleted to reclaim space.
