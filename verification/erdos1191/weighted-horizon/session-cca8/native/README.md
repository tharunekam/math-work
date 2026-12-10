# Assigned-horizon finite mass transfer: native receipts

Session `sess-20261210-0036-cca8`; claim `be3d19970335c06c8972f487c278832ce81dbc25`. This evidence covers the finite proxy-weight and original-gap mass transfer, including the concrete power-of-four assignment. The parent Erdős 1191(i) H2 problem remains open.

## Result

All five exact source modules compiled successfully with `-DwarningAsError=true`. The new proxy scalar module and final mass module produced empty stdout and stderr. The unmodified C022 bridge prints five named axiom reports as part of its original source. A separate audit of all 38 public theorems across the five modules passed with no unexpected declarations, duplicate reports or disallowed axioms. Three core declarations need no axioms; every remaining report uses a subset of `propext`, `Classical.choice`, and `Quot.sound`.

The original `leanchecker` executable separately replayed declarations of each of the five target modules against its imported environment, returning exit 0 each time. This was target-module replay, not a full `--fresh` replay of all imported Mathlib declarations or an external verification engine.

## Inputs and setup

- Original Linux Lean 4.33.1 archive: `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235` (570405234 bytes). The streaming extractor verified the compressed archive digest before executing any extracted compiler binary. To fit the host, it omitted static archives and unused source files; exact retained and omitted byte totals are in `setup/sdk-extraction.json`.
- Compiler commit: `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Formal Conjectures pin: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; its exact toolchain and package manifest are retained. These modules use Lean core and Mathlib directly, so no Formal Conjectures source build is required.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`. All nine package revisions match the original Formal Conjectures manifest. The pinned Cache library was built as oleans and its official CLI run through the interpreter, fetching the five required Finset module closures (831 successfully decompressed files).

## Evidence and reproduction

`sources.json` lists byte lengths, SHA-256 hashes, Git blobs and produced olean fingerprints. `source-snapshots/` preserves the exact final source bytes with a supplementary `.txt` suffix so they do not create extra Lean module paths. The original files belong under `lemmas/`. Start from a clean stage, use the SDK/package locations in `setup/environments.json`, and run each recorded `command.json` in order: original endpoint, compatible prior helper, C022 bridge, corrected proxy scalar, final mass. The listed environment paths are absolute paths from this run and may be relocated together. No substitute theorem or modified package pin was used.

Each compile, audit and replay preserves the command, exit and raw streams; `kernel-replay/modules.json` additionally records each actual leanchecker invocation. `audit/Audit.lean` is the exact separate audit module. `audit/axioms-checked.json` contains all 38 named results. `attempts/initial-scalar/` preserves the first draft and all three diagnostics before the author corrected it. The only omitted recorded stream among setup/build commands is cache transfer progress, retained by length and digest. No CI job, registered submission or proof-body modification was performed by the verifier.
