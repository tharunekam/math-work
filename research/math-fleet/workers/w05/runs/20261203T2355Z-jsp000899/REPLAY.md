# Reproducing a captured research checkpoint

The capture preserves the source directories below this run directory. Historical receipt commands refer to them as `research/<directory>/...`, because that was their location in the working environment.

For a fresh replay, use an isolated working directory and place this captured run tree at its `research` path, or create a local `research` symlink to the captured tree. Run the saved commands from that working directory. Do not run against another worker's mutable sources or reuse another live run's temporary output names. Use unique local temporary files for generated inputs and executables; the literal `/tmp` names in historical receipts document the actual original runs.

Check file hashes against the relevant checkpoint manifest and family receipt. The exact compressed inputs are committed for the large searches. A normal replay needs Python and the named packages, plus a C++20 compiler for the graph searches. The small `three_pentagons/check.py` calculation uses only the Python standard library. The saved C++ sources can be compiled directly; the generators and build-expansion scripts are also preserved.

The Lean scripts describe the original shared-runtime check exactly, including its version, imports, source hash, and common runtime lock. On another machine install or select those pinned dependencies, use its own equivalent runtime location, and record the actual new command and result. Do not treat a stored receipt as a new execution. The Lean files prove supporting polynomial implications only.

The reports identify completed scopes and unfinished research separately. Zero candidates in a label-family search does not exclude arbitrary configurations outside that family. A checkpoint is not an accepted solution or an award decision.
