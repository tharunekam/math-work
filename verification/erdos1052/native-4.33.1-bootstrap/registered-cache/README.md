# Native cache for the registered Erdős 1052 reductions

The cache contains four modules of the original upstream ancestry built from source by Lean 4.33.1 on 64-bit Linux. Each per-module archive includes its `.olean`, `.ilean`, generated C, Lake hash companions and genuine Lake trace. The manifest ties the archive and every member to SHA-256 and each registered source to its upstream Git blob. The files are verified build inputs for later stock checks. A submitted theorem still requires the unmodified upstream checker to run its signature and axiom audit.

Start with the native bootstrap's private formal-conjectures build and its exact Lean executable first on PATH. Use an upstream or clean submission checkout whose HEAD contains the original registered sources. Use a new private formal project if existing artifacts differ. The following commands are run from this cache directory, with both paths replaced by absolute paths.

```sh
python3 restore.py /path/to/runtime/formal /path/to/checker --verify-archives-only
python3 restore.py /path/to/runtime/formal /path/to/checker
```

The restorer verifies original source bytes directly in Git and checks the toolchain and all package revisions. It installs the library settings used by the pinned upstream checker. It checks every archive member before installing files, then asks Lake to validate all four real traces with `--no-build`. A Lake failure is a cache miss for that environment.

For an independent source replay, prepare a second bootstrap directory with the canonical 1052 root built and the selected registered module absent. This command omits the first module's cached artifacts, compiles its upstream source using normal Lake, then checks all four targets.

```sh
python3 restore.py /path/to/second/formal /path/to/checker --replay OMAReductions.R_Erdos1052_erdos_1052_R1
```

After restoring, run the upstream leaf checker from the clean proof checkout using its original `tools/check.sh`, the pinned formal project in `OMA_FC`, and `OMA_CHECK_GIT_SOURCE=1`. Record its raw verdict, output streams, exact head and exit status for each proof.

The recorded relocation test copied the already-built canonical formal-conjectures base to a second Git checkout with an empty registered artifact area. The restorer validated every member and stock Lake reported all four targets up to date across 8,991 jobs, exit 0. The test receipt is in `restore-receipt.json`.

For the largest module, place all numbered `.part-NNN` files beside the manifest. The restorer checks the name, size and SHA-256 of each part, assembles them in its temporary directory, and checks the whole archive digest before inspecting its members. A complete original archive also works.
