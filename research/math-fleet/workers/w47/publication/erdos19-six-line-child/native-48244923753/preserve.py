"""Preserve exact compiled checkpoints and complete E19 stock diagnostics."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess
import tarfile

formal = Path("formal").resolve()
out = Path("results").resolve()
out.mkdir(exist_ok=True)
files = []
for directory in ("OMAReductions", "OMAStatements", ".lake/build"):
    root = formal / directory
    if root.exists():
        files.extend(path for path in root.rglob("*") if path.is_file() and not path.is_symlink())
for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
    path = formal / name
    if path.exists():
        files.append(path)
files = sorted(set(files))
rows = []
archive = out / "compiled-checkpoint.tar.gz"
with tarfile.open(archive, "w:gz") as bundle:
    for path in files:
        relative = path.relative_to(formal).as_posix()
        with path.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        rows.append({"path": relative, "bytes": path.stat().st_size, "sha256": digest})
        bundle.add(path, arcname=relative, recursive=False)
with archive.open("rb") as stream:
    archive_digest = hashlib.file_digest(stream, "sha256").hexdigest()
manifest = {"created_at": datetime.now(timezone.utc).isoformat(),
            "source_commit": "9b361c68cd0fe7c5f2ef1087c6a290a57b9c4bff",
            "formal_conjectures_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
            "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
            "lean_archive_sha256": "88c45aad985b5d2a8d925fe10bd1296bd35f66f408480ab182d3facccd065a9d",
            "lean": subprocess.check_output(["lean", "--version"], cwd=formal, text=True).strip(),
            "archive_sha256": archive_digest,
            "archive_bytes": archive.stat().st_size, "files": rows}
(out / "compiled-checkpoint.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
print("E19_CHECKPOINT " + json.dumps(manifest, separators=(",", ":")), flush=True)
for pattern in ("*.verdict.json", "*.exit", "*diagnostics.txt", "prebuild.json"):
    for path in sorted(out.glob(pattern)):
        print("E19_NATIVE_FILE " + path.name + " " + path.read_bytes().hex(), flush=True)
