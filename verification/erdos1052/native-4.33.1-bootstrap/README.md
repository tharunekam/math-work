# Native Lean 4.33.1 bootstrap for Erdős 1052

On x86-64 Linux with Git, Python 3.11+, curl, tar and zstd, run the bootstrap from a checkout of this directory. Supply a dedicated directory on disk.

```sh
python3 bootstrap.py /absolute/path/to/runtime
python3 bootstrap.py --verify-only /absolute/path/to/runtime
```

The bootstrap fetches the pinned release and shallow source commits, restores the official Mathlib cache, and builds the 280 required formal-conjectures modules from original source. It verifies the release archive, toolchain version, pinned Lake manifest, package revisions, tracked Lean sources and resulting module files. The exact top-level module target is `+FormalConjectures.ErdosProblems.«1052»:olean`. The plus sign selects a module when a library has the same name. The guillemets preserve Lean’s string component for the numeric file name.

The run recorded in `root-receipt.json` started with 17 GiB of free workspace disk, 9.7 GiB RAM and zero swap. It restored 8,690 official cached Mathlib/dependency artifacts. Full public and legacy `import Mathlib` probes peaked at 4,299,728 and 6,233,816 KiB RSS. Broad imports ran alone on one CPU with one Lean worker. During the original build, up to three distinct smaller modules ran together. The portable script uses the conservative serial schedule throughout. It can take longer. Lake reuses its traces when rerun. The receipt includes both the first successful canonical root build and the successful replay.

The root receipt covers the canonical parent import. Each proposed theorem still requires its own upstream checker, declaration guard and axiom audit.
