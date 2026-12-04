# Independent Lean helper verification — prepared v4

**Prepared offline and uncompiled.** V4 changes receipt observability for the same ten-module, 69-report proof request. It replaces the prepared v3 packet before the first launch; v1, v2 and v3 remain frozen and unchanged. Root owns publication of this single latest packet at the same destination, workflow identity and review branch.

The Lean sources, `helper-request.json`, `run_hosted.py`, `run_hosted.sh`, compiler/runtime pins, resource limits and strict allowed axioms are byte-identical to v3. Consequently the unchanged helper request and its generated receipts still identify **request revision 3**; this surrounding delivery packet and its manifest identify **packet revision 4**. The only runtime change is the workflow finalizer's `run` block.

## Console receipt recovery

After running the receipt command, the finalizer prints exactly one line of each form:

```text
HELPER_RECEIPT_SHA256=<SHA256 of emitted bytes>
HELPER_RECEIPT_BYTES=<byte length>
HELPER_RECEIPT_BASE64=<one unwrapped Base64 encoding of the actual receipt file>
HELPER_FINALIZER_EXIT=<preserved failure or success exit code>
```

Decode the Base64, check the byte count and SHA256, then inspect the JSON. A false receipt is emitted before the finalizer exits nonzero. An absent checkout creates and emits a minimal false receipt. Stale prior receipts, malformed receipts and receipts exceeding 512 KiB are preserved separately in the artifact; a clearly identified false fallback becomes the actual `research-helper-receipt.json` in the latter failure cases. Oversized originals are not scanned or hashed by the finalizer. Artifact upload retains `if: always()`.

## First-launch destination

Copy this directory's packet files to:

`verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean/`

Copy `replay.yml` to:

`.github/workflows/c3333-independent-lean.yml`

Use only branch:

`verification/math-fleet/20261204-c3333-53e3f53c6189`

The parent coordinator must permit GitHub traffic after the shared cooldown. The existing sixteen exact guarded paths and concurrency group are unchanged; no separate runtime emitter file or extra trigger was added. This preparation made no remote change and started no hosted job. Do not publish earlier packet revisions as separate requests.

All ten compilations and all 69 strict axiom reports must pass. A future successful helper receipt may set `helper_check_passed: true`; `official_checked`, `full_root_accepted` and `publication_ready` remain false. The full source/semantic review and remaining physical-to-CNF obligations are preserved in `SOURCE_REVIEW.md`.

## Offline controls and manifest

`reference/receipt-console-controls.json` records six actual executions of the workflow's finalizer in temporary offline workspaces. The required minimal false receipt and the actual prepared driver's empty-results false receipt both decode byte-for-byte, and explicit nonzero exits are preserved. The other controls cover stale output after failed generation, a false receipt with a zero command exit, malformed JSON and oversized output. Synthetic fixtures are identified; no control compiles or accepts a proof.

Repeat packet validation with:

```sh
python3 -B hosted-lean-review-v4/review/static_check.py --packet hosted-lean-review-v4 --original a214294-review --frozen-v1 hosted-lean-review --frozen-v2 hosted-lean-review-v2 --frozen-v3 hosted-lean-review-v3 --check-manifest
```

Repeat the console controls with:

```sh
python3 -B hosted-lean-review-v4/review/check_receipt_console.py --packet hosted-lean-review-v4
```

`STATIC_REVIEW.json` records local validation. `source-provenance.json` binds the source and control evidence. `MANIFEST.json` binds every other packet file. None is a Lean kernel verdict.
