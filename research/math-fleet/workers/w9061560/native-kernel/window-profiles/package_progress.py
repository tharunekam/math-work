"""Checkpoint completed kernel modules while retaining explicit pending module lists."""
from datetime import datetime, timezone
from pathlib import Path
import gzip
import hashlib
import io
import json
import re
import tarfile

from package_closed_profile import checked_module


D = Path(__file__).resolve().parent
OUT = D.parent / "balanced-repaired"
BINARY_SHA = hashlib.sha256((D / "runtime/bin/lean").read_bytes()).hexdigest()
members = {}
checked = {}
plans = {}
for filename in ["P80FastW.json", "P82SparseW.json"]:
    data = (D / filename).read_bytes()
    plan = json.loads(data)
    accepted = []
    for name in plan["modules"]:
        try:
            source, receipt_path, receipt = checked_module(name, BINARY_SHA)
        except (OSError, ValueError, AssertionError):
            continue
        accepted.append(name)
        checked[name] = (source, receipt_path, receipt)
    plans[filename] = {
        "sha256": hashlib.sha256(data).hexdigest(),
        "accepted": accepted,
        "pending": [name for name in plan["modules"] if name not in accepted],
        "total": len(plan["modules"]),
    }
    members[filename] = data
pending = list(checked)
external = set()
while pending:
    name = pending.pop()
    source, receipt_path, receipt = checked[name]
    members[name + ".lean"] = source.read_bytes()
    members["kernel-receipts/" + name + ".json"] = receipt_path.read_bytes()
    for line in re.findall(r"^import\s+([^\n]+)", source.read_text(), re.MULTILINE):
        for dependency in line.split():
            if dependency in checked or dependency in external:
                continue
            if not (D / (dependency + ".lean")).is_file():
                assert dependency in {"Init", "Std", "Lean"} or dependency.startswith(("Init.", "Std.", "Lean.")), dependency
                external.add(dependency)
                continue
            checked[dependency] = checked_module(dependency, BINARY_SHA)
            pending.append(dependency)
record = {
    "checked_at": datetime.now(timezone.utc).isoformat(),
    "scope": "Completed individual numerical modules in profiles12 and13. Each explicit pending list remains unproved by this partial archive.",
    "plans": plans,
    "checked_import_closure_modules": len(checked),
    "external_original_runtime_modules": sorted(external),
    "lean_binary_sha256": BINARY_SHA,
    "sources": {
        name: {"source_sha256": receipt["source_sha256"], "olean_sha256": receipt["olean_sha256"]}
        for name, (_, _, receipt) in checked.items()
    },
}
members["progress.json"] = (json.dumps(record, indent=2, sort_keys=True) + "\n").encode()
for filename in ["package_progress.py", "package_closed_profile.py", "verify_window_dag.py", "resume_windows.py"]:
    members[filename] = (D / filename).read_bytes()
buffer = io.BytesIO()
with tarfile.open(fileobj=buffer, mode="w", format=tarfile.USTAR_FORMAT) as archive:
    for name, data in sorted(members.items()):
        entry = tarfile.TarInfo(name)
        entry.size = len(data)
        entry.mode = 0o644
        entry.mtime = 0
        archive.addfile(entry, io.BytesIO(data))
path = OUT / "profile12-13-progress-0328.tar.gz"
path.write_bytes(gzip.compress(buffer.getvalue(), compresslevel=9, mtime=0))
with tarfile.open(path) as archive:
    for name, data in members.items():
        assert archive.extractfile(name).read() == data, name
record["archive"] = path.name
record["archive_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
(OUT / "profile12-13-progress-0328.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
state = json.loads((OUT / "STATE-profile14.json").read_bytes())
state["updated_at"] = record["checked_at"]
state["native_kernel"]["profile12_13_progress"] = {
    "archive": "native-kernel/window-profiles/" + path.name,
    "archive_sha256": record["archive_sha256"],
    "scope": record["scope"],
    "accepted_counts": {name: len(plan["accepted"]) for name, plan in plans.items()},
    "total_counts": {name: plan["total"] for name, plan in plans.items()},
}
state["latest_live_guard"] = "publication/green-live-0310.json"
state["latest_fork_guard"] = "publication/green-fork-current.json"
(OUT / "STATE-profile-progress.json").write_text(json.dumps(state, indent=2, sort_keys=True) + "\n")
print(json.dumps({"counts": state["native_kernel"]["profile12_13_progress"], "bytes": path.stat().st_size}))
