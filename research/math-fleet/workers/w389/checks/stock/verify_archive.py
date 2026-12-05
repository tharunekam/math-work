"""Verify a downloaded official W389 artifact against the exact three-file submission."""
from hashlib import sha1, sha256
import json
from pathlib import Path
import re
import sys
from zipfile import ZipFile

archive_path, packet_path, expected_digest, report_path = map(str, sys.argv[1:])
raw = Path(archive_path).read_bytes()
digest = sha256(raw).hexdigest()
assert digest == expected_digest.removeprefix("sha256:")
packet = json.loads(Path(packet_path).read_bytes())
with ZipFile(archive_path) as archive:
    entries = {item.filename: archive.read(item) for item in archive.infolist() if not item.is_dir()}
assert len(entries) > 10
for row in entries["SHA256SUMS"].decode().splitlines():
    fingerprint, name = row.split(maxsplit=1)
    assert sha256(entries[name.removeprefix("./")]).hexdigest() == fingerprint, name
verdict = json.loads(entries["verdict.json"])
path = verdict["file"]
spec = packet["sources"][path]
source = entries["submission.lean"]
actual_blob = sha1(f"blob {len(source)}\0".encode() + source).hexdigest()
assert actual_blob == spec["git_blob"] == entries["source.blob"].decode().strip()
assert sha256(source).hexdigest() == spec["sha256"]
assert len(source) == spec["bytes"]
assert verdict["ok"] is True and verdict["verdict"] == "accepted" and not verdict["errors"]
assert entries["checker.exit"].strip() == entries["lint.exit"].strip() == b"0"
assert json.loads(entries["lint.txt"])["ok"] is True
assert b"Lean (version 4.33.1" in entries["lean-version.txt"]
assert b"0df444a360eaa60ab8c11dca51a86af692955474" in entries["package-pins.tsv"]
log = verdict["log"]
assert "OMA_AUDIT_" in log and "sorryAx" not in log
audit = re.search(r"depends on axioms:\s*\[([^\]]*)\]", log)
assert audit is not None or "does not depend on any axioms" in log
axioms = sorted(x.strip() for x in audit.group(1).split(",") if x.strip()) if audit else []
assert set(axioms) <= {"propext", "Quot.sound", "Classical.choice"}
assert entries["checker.log"] == b""
report = dict(source=path, blob=actual_blob, source_sha256=spec["sha256"],
              official_result=verdict["verdict"], target=verdict["target"], axioms=axioms,
              lint_exit=0, kernel_exit=0, command=entries["command.txt"].decode().strip(),
              version=entries["lean-version.txt"].decode().strip(), checker_stdout="",
              hashes=entries["revisions.txt"].decode().split(), zip_sha256=digest,
              artifact_bytes=len(raw), run_url=entries["run-url.txt"].decode().strip())
Path(report_path).write_text(json.dumps(report, indent=2) + "\n")
