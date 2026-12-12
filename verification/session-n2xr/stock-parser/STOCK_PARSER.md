# Read-only stock diagnostic parser

`parse_stock_diagnostics.py` reads an already authenticated, extracted artifact
from the session's unchanged stock-check workflow. It writes only JSON to
standard output. It does not execute shell trace text, import checker code,
modify an artifact, run Lean, or replace the official checker verdict.

## Usage

Run from `/workspace/scratch/68e06c5b6da3`. Save output outside the input archive.

```bash
python3 e64-common-review/parse_stock_diagnostics.py \
  math-work/verification/session-n2xr/stock-run-48899253955/archive \
  --expected-source-sha256 f6dfd8ac109ea14782ba766d6bf120f7d70d8897e207351bd3509989550263a1 \
  > e64-common-review/v4-stock-parsed.json
```

For V5, supply its extracted archive and the pinned source hash
`8cc124a28e2ef4de67c9d5429cc495a1ce8103540b3d7a077b4e908a02580241`.
Add `--summary-only` to omit the complete raw capture, formatted log, and
individual diagnostic records from the output.

The final recorded `stock-check` command is selected automatically, including
`stock-check-after-prebuild` when that fallback was used. The parser checks the
selected command against the final receipt. An explicit final command can be
selected with `--command-name`.

## Bindings and preservation

- The submitted source must match the caller's explicit SHA-256 pin, candidate
  manifest, receipt, byte counts, and Git blob identities.
- The selected stderr must match its command-record hash. All files consumed
  by the parser must match their entries in `SHA256SUMS.json`.
- The standalone command records and verdict must equal their receipt copies.
- Only the single `MSGS=` assignment is decoded. Bash's later `printf` copies,
  formatted `LOG`, and verdict excerpts are never counted as new diagnostics.
- Original JSON objects, generated positions, raw lines, the complete capture,
  and the stock formatted log are retained. No text is shortened.
- `INSERTED` supplies the source-position offset. V4 records `2 127`: the
  checker inserted 127 lines after submitted line 2. Source positions use the
  same correction threshold as the stock checker. Inserted guard definitions
  and the appended audit commands are labelled separately.
- Guard, nonce, and axiom-report observations preserve their generated file,
  exact lines, severity, caption, and column requirements. These observations
  do not create a new acceptance verdict.

Multiple `MSGS` assignments, unsupported ANSI-C xtrace quoting, missing
bindings, or checksum mismatches fail explicitly with exit code 2. Artifact
authentication outside the archive remains the caller's responsibility.

## Validation completed

The authenticated V4 artifact yields exactly **262 messages: 101 errors and
161 warnings**, matching every original message object from the earlier
manual extraction. Its first generated diagnostic at line 133 maps to source
line 6; its last source error is line 6860. No audit nonce or success marker
was emitted before the compiler reached its error limit.

Validation also checked rejection of a wrong source pin and a second capture,
and tested position binding of synthetic guard/nonce/axiom messages in memory.
Those synthetic messages are parser tests only and are not checker receipts.
See `stock-parser-validation.json` for the parser hash and validation results.
