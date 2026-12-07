"""Checkpoint completed kernel modules while retaining explicit pending module lists."""
from datetime import datetime, timezone
from pathlib import Path
import argparse
import gzip
import hashlib
import io
import json
import re
import tarfile

from package_closed_profile import checked_module


D = Path(__file__).resolve().parent
OUT = D.parent / "balanced-repaired"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("plans", nargs="+")
parser.add_argument("--state", required=True, type=Path)
parser.add_argument("--stem", required=True)
args = parser.parse_args()
assert re.fullmatch(r"[a-zA-Z0-9_-]+", args.stem), args.stem
state = json.loads(args.state.read_bytes())
path = OUT / (args.stem + ".tar.gz")
assert not path.exists(), "Choose a fresh checkpoint name to preserve the sealed archive"
BINARY_SHA = hashlib.sha256((D / "runtime/bin/lean").read_bytes()).hexdigest()
members = {}
checked = {}
plans = {}
for filename in args.plans:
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
    "scope": "Completed individual numerical modules in the listed plans. Each explicit pending list remains unproved by this partial archive.",
    "prior_state_sha256": hashlib.sha256(args.state.read_bytes()).hexdigest(),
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
path.write_bytes(gzip.compress(buffer.getvalue(), compresslevel=9, mtime=0))
with tarfile.open(path) as archive:
    for name, data in members.items():
        assert archive.extractfile(name).read() == data, name
record["archive"] = path.name
record["archive_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
(OUT / (args.stem + ".json")).write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
state["updated_at"] = record["checked_at"]
state["native_kernel"]["active_profile_progress"] = {
    "archive": "native-kernel/window-profiles/" + path.name,
    "archive_sha256": record["archive_sha256"],
    "scope": record["scope"],
    "accepted_counts": {name: len(plan["accepted"]) for name, plan in plans.items()},
    "total_counts": {name: plan["total"] for name, plan in plans.items()},
}
(OUT / ("STATE-" + args.stem + ".json")).write_text(json.dumps(state, indent=2, sort_keys=True) + "\n")
print(json.dumps({"counts": state["native_kernel"]["active_profile_progress"], "bytes": path.stat().st_size}))
