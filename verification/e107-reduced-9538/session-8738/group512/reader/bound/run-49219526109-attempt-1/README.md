# Actual Group512 run: bound reader

Session: `sess-20261214-0409-8738`.

This directory binds the previously reviewed reader to actual GitHub run
`49219526109`, attempt `1`, workflow `453032608`, job `151417703990`, and
activation commit `9f84ae6f5f256cb9541eacce6336618f1ccb6c16`.
The recorded initial observation is **in progress**, not an acceptance receipt.

`bind_reader.py` checks the direct API metadata and reads all control bytes from
immutable Git objects. It changes exactly five identity constants and four
source hashes. Its inverse recovers the complete reviewed unbound reader;
all acceptance logic beginning at `STRICT_FLAGS` is byte-identical.
The original unbound reader remains unchanged in the parent directory.

The pinned controls are the enabled request and live workflow at the activation
commit, the unchanged Group512 driver, and `lakefile.toml` at the exact formal
conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
`binding-review.json` records the complete identities and reversible edits.
`metadata/` retains full direct API observations. `sources/` retains the exact
four immutable source files for independent artifact authentication.

After the actual run completes, obtain its direct final API objects named
`run-final.json`, `jobs-final.json`, and `artifact.json` in a separate metadata
directory. Download the original artifact ZIP by its actual artifact ID. Run:

```bash
python audit_artifact.py /path/to/original-artifact.zip \
  --metadata /path/to/final-metadata \
  --sources sources \
  --report /path/to/independent-audit.json \
  --text-output /path/to/authenticated-text
```

This preparation has not executed the reader against an artifact, run Lean, or
established Group512 acceptance. A successful result must authenticate all seven
stock checks, seventeen compiler/kernel pairs, exact type and axiom contracts,
raw streams, runtime and import objects, source identities, and final API origin.
It closes only cases `[512,657)`; the remaining quadrant and root premises remain
separate obligations.
