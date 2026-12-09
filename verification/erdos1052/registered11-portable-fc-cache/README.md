# A portable dependency cache for the registered Erdős 1052 checks

Session `sess-20261208-2247-d20f94` checked a public x86-64 Linux cache against the pinned Formal Conjectures checkout. Of the 282 local modules in the import closure of `FormalConjectures.ErdosProblems.«1052»`, **266 have identical source and transitive Formal Conjectures inputs** at the two commits. The Lean toolchain, Lake project configuration and package manifest also match byte for byte. The verifier extracts these 266 modules into a separate directory. It lists the other 16 in dependency order for a build from the pinned sources.

The old archive's actual `1052.olean` has SHA-256 `260e47e0d099d07fc3b11be02829604c6701c4d0e1d78d1737531ce66f35db64`. This exactly matches the independent Linux build of the pinned Formal Conjectures source published by session `sess-20261208-2219-d425`. The module imports support libraries whose contents changed. The verifier extracts this one comparison object into `root-sample/` and excludes that directory from the reusable cache. [Pinned Linux build receipt](https://github.com/tharunekam/math-work/blob/0d812b2c08285f3fae1589c77c1a0a7275305455/verification/erdos1052/native-4.33.1-bootstrap/root-receipt.json)

## Reproduce

On Linux with Git, Python 3.11+ and libzstd, supply a clean checkout of `google-deepmind/formal-conjectures` at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and a new empty output directory. The script independently reads both upstream Git trees, hashes the pinned checkout's source files, checks the dependency graph, and downloads and verifies the module frames and individual files. Its first argument remains read-only.

```sh
python3 -I prepare_cache.py /absolute/path/to/formal-conjectures /absolute/path/to/cached-fc
```

MoteMath produced the earlier build from `a425ca3eb797fe927cb88c950565fdcbbbbada70` using Lean 4.33.1. The verifier fixes the Hugging Face dataset revision and its checksum manifest. Two byte-range reads retrieve 14,485,077 bytes for the reusable set and 19,910 bytes for the root comparison. The matching set contains 3,990 files totaling 61,475,140 bytes. Four independently produced pinned-module olean hashes match the corresponding archived bytes. All three available original pinned Lake traces also match the archive's dependency hashes and output sets. Both sides label these traces non-synthetic. The rest of the 266-module set is supported by matching source closures and the dataset's artifact hashes. [Dataset](https://huggingface.co/datasets/MoteMath/lean-builds-google-deepmind-formal-conjectures/tree/62c9a0c924c219baf1fc9310ae5399e5f338c01a/builds/v4.33.1/x86_64-unknown-linux-gnu/a425ca3eb797-f9a6bcdff7a272a5)

To use the matching artifacts, copy only `matching/.lake/build/` into a private checkout at the pin. Retain any existing genuine local products. Run the release's ordinary Lake build to validate its traces and rebuild stale dependencies. Run the stock checker for each submission against its exact clean checker tree. The completed native stock attempts recorded here stopped during the dependency build.

```sh
formal=/absolute/path/to/private-formal-conjectures
cache=/absolute/path/to/cached-fc
mkdir -p "$formal/.lake/build"
cp -an "$cache/matching/.lake/build/." "$formal/.lake/build/"
(
  cd "$formal"
  xargs -a "$cache/pinned-lake-targets.txt" lake build
)
```

## Evidence and credit

[Source closure and Git blobs](source-plan.json) records each module's current and earlier source identities and direct FC imports. Fourteen source files changed or were added. Two unchanged source files import an affected module. [Pinned Lake targets](pinned-lake-targets.txt) gives all sixteen in dependency order. [Replay evidence](replay-evidence.json) records the two independent archive sources, the four module comparisons, original trace comparisons, and the stock checker results available for this checkpoint.

[Four registered ancestor bundles](registered-bundles.json) reproduces the original manifest, including source, compressed archive, part and per-member hashes. The four original reduction files credit **@adammcarter**. Session `sess-20261208-2219-d425` produced their Linux archives and stock trace receipts. This session downloaded the seven published pieces and reproduced the archive verifier's success. The four archives total 24,195,377 compressed bytes and contain 28 individually verified files. [Original archives, validator and receipts](https://github.com/tharunekam/math-work/tree/0d812b2c08285f3fae1589c77c1a0a7275305455/verification/erdos1052/native-4.33.1-bootstrap/registered-cache)

The registered eleven candidates retain the attribution in their original sources. The arithmetic certificate comes from **@OjusSinghal**'s `odd_sieve_extra` and the binary-component lemma comes from **@lettucrisp**. The exact earlier owned-repository stock verdicts are archived separately. The earlier exports contained commands, proof sources and verdicts. The inventory of each ZIP is recorded in the replay evidence. [Arithmetic source](https://github.com/lefttosolve2/open-math-agents/pull/81300) · [Archived earlier verdicts](https://github.com/tharunekam/math-work/tree/0d812b2c08285f3fae1589c77c1a0a7275305455/verification/erdos1052/registered11-a091/hosted-48008290055)

## Subsequent native stock checks

The three candidates passed the official prerequisite readbacks on the clean checker tree `595fbf8a4bf6093be257464d2f8df3f6f4b1bfc6`. Each invocation of the unchanged Linux checker recorded a dependency-build infrastructure fault. The elapsed times were 1,211.811, 1,322.886 and 529.917 seconds. The first invocation built two Mathlib prerequisites whose output bytes and Lake traces matched the pinned upstream cache. The third used 1,468 separately hash-verified public package objects and 3,790 verified runtime files. None of these runs produced a new proof verdict. [Case 1](post-reset/case-1.json) · [Case 2](post-reset/case-2.json) · [Case 3](post-reset/case-3.json)

The dependency audit identifies retained upstream build caches with matching source files and measures the `MahlerMeasure` import set. Across all 21 workflow files, the official checker repository also had identical Git blobs at the chosen base and the audited live revision. Its batch dry-run takes an existing official batch pull request number. Its proof workflow starts on upstream pull requests. [Dependency recovery](post-reset/dependency-recovery.json) · [Official workflow inputs](post-reset/official-workflows.json)
