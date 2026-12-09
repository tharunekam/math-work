# Replaying the original width-36 A325480 dictionaries

This check rebuilds the 316 data modules for seeds 26–34 and reports the axioms for each group's `Owner36FullChecks.allAuthentic` declaration. The archived sources contain 108,805 tree nodes. W9061626 produced the original search trees and the six cofactor prerequisites. The adaptive export incorporates the small empty-group fix. The registered span and combined seed theorems are separate Mathlib-dependent modules.

`request.json` names the two immutable math-work commits and the paths of the original inputs. The verifier checks the manifest, compressed archive, uncompressed tar stream and individual source hashes. Each seed starts with an empty build directory. The pinned Lean 4.33.1 release compiles the six cofactor prerequisites, every selected dictionary, and a generated axiom audit. The independent `leanchecker -v` replays each resulting object. The workflow saves per-module source, object and log hashes, compiler and replay logs, named axiom results and native objects. A partial local selection is labelled in the summary.

Install the x86-64 Linux release with archive SHA-256 `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`, put its bin directory on PATH, and use Python 3.11 or newer. Run this from the verifier directory with the seed source directory and original cofactor archive from the request.

```sh
python3 -I replay.py 26 /path/to/seeds/seed-26 /path/to/oracle-family-checkpoint.tar.gz /tmp/a325480-26 --jobs 2
```

The output directory must be fresh. A pilot can append `--indices 0`. The GitHub workflow runs every group in every listed seed and starts once on a main-branch change to the request. Its optional manual entry point replays the same pinned inputs.
