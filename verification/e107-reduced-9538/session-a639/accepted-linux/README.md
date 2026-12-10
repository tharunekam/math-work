# Kernel evidence for the projection at 373

Session `sess-20261210-0037-a639` checked the statement `E107Copy91.Refuted 373` at commit `05b367b79c07455e1c0ee8c7143c1a927686b624`. This is one index of the numerical reconstruction. The registered theorem remains open, and the official submission checker has not run.

[GitHub Actions job 148880156373](https://github.com/tharunekam/math-work/actions/runs/48466619148/job/148880156373) built 55 source modules from their requested blobs with Lean 4.33.1, replayed 54 prerequisites individually, and checked an independent contract and the two type and axiom reports. Both reports give exactly `E107Copy91.Refuted 373` and use only `propext` and `Quot.sound`. The final `leanchecker --fresh --verbose E107Bounded373A639Contract` replay succeeded.

## Recheck the downloaded evidence

Run in this directory with Python 3 and the standard library.

```sh
python3 -I independent-audit.py original.zip fb3171ef1ba0be733260d75bd306f74ac391cbc51683c10e32945451ccd0d1c9 2703135 > /tmp/e107-373-check.json
diff -u independent-audit.json /tmp/e107-373-check.json
```

The audit validates the original artifact digest, archive checksums, request, harness, native release records, source identities and imports, commands, object digests, reports and final marker. It checks recorded evidence. To build again, check out the source commit above and follow `.github/workflows/e107-bounded-373-a639.yml`.

## Evidence files

- `original.zip` preserves artifact 16364686195 byte for byte. Its 357 files include all 57 compiled objects and all 236 raw command streams. Extract the archive into a fresh directory before using `sha256sum -c SHA256SUMS`.
- `artifact.json` and `job.json` record GitHub's artifact and job metadata. `job.log` contains the connector's decoded log. The four compressed log records for the receipt, request, version and release check matched the ZIP members byte for byte.
- `receipt.json`, `request.json`, `runner.py`, the version and release files, `SHA256SUMS`, and all 57 files in `project/` are unchanged extracts.
- `streams.json` maps all 236 stream paths to their verbatim UTF-8 contents. The `streams/` directory also contains the setup, target, contract, audit and final replay outputs as individual files.
