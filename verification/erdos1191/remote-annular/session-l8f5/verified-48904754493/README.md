# Reproducing this receipt review

This directory preserves the exact textual evidence for E1191 run
`48904754493`, attempt 1, commit
`1479ff5ffb8741354e51a9968bccec5f3e0b8f78`. Read `RECEIPT.md` for the
mathematical scope and native check results. The original verification
directory's README and request describe the complete source-to-native build.

Check the compact files first:

```sh
sha256sum -c SHA256SUMS
```

Download artifact `16586680828` from the run's GitHub Actions page or the
authenticated Actions artifacts API. Retain the original ZIP without
repacking it. It must be 2,307,801 bytes with SHA-256
`386940baa6afe3b837583fad1ca6e7835ad652077a3176ba432d764c353b1c22`.
Fresh metadata can be read from:

- `GET /repos/tharunekam/math-work/actions/runs/48904754493`
- `GET /repos/tharunekam/math-work/actions/artifacts/16586680828`

The captured complete API responses are `github-run.json` and
`github-artifact.json`. Authenticate the original ZIP with:

```sh
python3 audit_artifact.py e1191-run48904754493-attempt1.zip github-run.json github-artifact.json reproduced-authenticated-receipt.json
cmp authenticated-receipt.json reproduced-authenticated-receipt.json
```

`raw-streams.json` is a lossless JSON map from each original `raw/` artifact
path to its UTF-8 content. To recover an individual stream, decode its JSON
value and encode that string as UTF-8; the result must match the corresponding
hash in `artifact-manifest.json` and `commands.json`. There are no rewritten
compiler messages, synthetic outputs or omitted resource reports.

The audit verifies evidence from this exact run; it does not execute Lean.
All native object and `.olean*` sidecar payloads needed for the audit are in
the authenticated ZIP. A new native run or a different attempt needs its own
independent API binding and reviewed auditor pins; it must not replace or
reuse this attempt's success assertion.
