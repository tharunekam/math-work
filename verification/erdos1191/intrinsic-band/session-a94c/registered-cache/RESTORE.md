# Restore the three registered Erdős 1191(i) ancestors

Use the pinned Linux x86-64 Formal Conjectures checkout with Mathlib and Lean 4.33.1 installed. Build or restore the original Erdős 1191 root from the companion `fc-cache` directory. Stage the three registered sources with the official `tools/oma_stage.lean` command recorded in `../registered-source-staging.json`, using upstream commit `e7f1d45366f0e97af5374f01e1f2034862ec00a4` and the destination Formal Conjectures checkout as the working directory.

Run from the Formal Conjectures root. Set `cache` to the directory containing this document.

```sh
cache=/absolute/path/to/registered-cache
python3 - "$cache" <<'PY'
import hashlib
import json
import subprocess
import sys
from pathlib import Path

cache = Path(sys.argv[1]).resolve()
manifest = json.loads((cache / "cache-manifest.json").read_text())
def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def revision(path):
    return subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()

assert revision(".") == manifest["formal_conjectures"]
assert revision(".lake/packages/mathlib") == manifest["mathlib"]
assert subprocess.check_output(["lean", "--version"], text=True).strip() == manifest["lean"]
for source in manifest["sources"]:
    assert sha(source["path"]) == source["sha256"]
root = manifest["required_original_root"]
assert sha(root["source"]["path"]) == root["source"]["sha256"]
assert sha(".lake/build/lib/lean/FormalConjectures/ErdosProblems/1191.olean") == root["olean_sha256"]
archive = cache / manifest["archive"]["path"]
assert sha(archive) == manifest["archive"]["sha256"]
for member in manifest["members"]:
    path = Path(member["path"])
    if path.exists() or path.is_symlink():
        assert path.is_file() and not path.is_symlink() and sha(path) == member["sha256"], path
subprocess.run(["tar", "--zstd", "--no-same-owner", "--skip-old-files", "--touch", "-xf", str(archive)], check=True)
for member in manifest["members"]:
    assert sha(member["path"]) == member["sha256"], member["path"]
print(f'Verified {len(manifest["members"])} restored build artifacts.')
PY
```

The archive contains Lake’s original `.olean`, `.ilean`, C output, output hashes and build trace for each ancestor. Lake generates setup JSON for the destination checkout. The manifest records the size and SHA-256 of each original setup. The byte roundtrip covers all archive entries and extraction into an empty directory. Reuse by Lake on a separate host also depends on that checkout’s toolchain, transitive inputs, options and build traces.
