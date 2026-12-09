# Restore the Erdős 1191 module

Run the following from the root of the Formal Conjectures checkout, with its pinned dependencies installed. Set `cache` to the directory containing this note. The commands require Python 3, Git, GNU tar and zstd.

```sh
cache=/absolute/path/to/fc-cache
python3 - "$cache" <<'PY'
import hashlib, json, subprocess, sys
from pathlib import Path

cache = Path(sys.argv[1]).resolve()
m = json.loads((cache / "cache-manifest.json").read_text())
digest = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
revision = lambda p: subprocess.check_output(["git", "-C", p, "rev-parse", "HEAD"], text=True).strip()
assert revision(".") == m["formal_conjectures"]
assert revision(".lake/packages/mathlib") == m["mathlib"]
assert digest(m["source"]["path"]) == m["source"]["sha256"]
archive = cache / m["archive"]["path"]
assert digest(archive) == m["archive"]["sha256"]
for item in m["members"]:
    p = Path(item["path"])
    if p.exists():
        assert p.is_file() and digest(p) == item["sha256"], f"Existing file differs: {p}"
subprocess.run(["tar", "--zstd", "--no-same-owner", "--skip-old-files", "--touch",
                "-xf", str(archive)], check=True)
for item in m["members"]:
    assert digest(item["path"]) == item["sha256"], item["path"]
print(f'Verified {len(m["members"])} restored module files.')
PY
```

The archive contains the original module libraries, C output, Lake hash sidecars and build trace from Lean 4.33.1. Lake generates its setup JSON for each checkout. The manifest records the original setup file's size and hash separately. The archived trace retains its original build log. See `byte-roundtrip.json` for the independent extraction results.
