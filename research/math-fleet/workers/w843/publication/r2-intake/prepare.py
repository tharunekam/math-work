"""Validate the accepted R2 intake with the unchanged publisher's own parser."""

from hashlib import sha1, sha256
from pathlib import Path
import importlib.util
import json
import shutil
import subprocess
import sys


HERE = Path(__file__).resolve().parent
AREA = HERE.parent
TARGET = "reductions/Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.lean"
ARCHIVE = "verification/oma-publication"
SOURCE = f"{ARCHIVE}/{TARGET}"
VERDICT = f"{ARCHIVE}/receipts/Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.json"


def git_id(raw):
    return sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()


def command(*args, cwd):
    return subprocess.run(args, cwd=cwd, check=True, capture_output=True).stdout.decode().strip()


source = (AREA / "r2-publish/Reduction.lean").read_bytes()
verdict = (AREA / "msys-47718359717/Reduction-verdict.json").read_bytes()
assert len(source) == 8361
assert git_id(source) == "6ccecd1c61a7917f93f97794e4f4a866e74cff6b"
assert sha256(source).hexdigest() == "7bc180ef7c9a51bdaa8c9cdb8df80011370f6d9c5b0dae8edbb66e15cc0e8490"
raw_verdict = json.loads(verdict)
assert raw_verdict["file"] == TARGET and raw_verdict["verdict"] == "accepted"
assert raw_verdict["ok"] is True
assert raw_verdict["prerequisite"] == "reductions/Erdos687.erdos_687.parts.iii.R3.H1.R1.lean"
assert raw_verdict["target"] == "OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1.H1"
assert raw_verdict["errors"] == []
publisher = HERE / "oma_publish.py"
assert git_id(publisher.read_bytes()) == "856d1b602654165b2bf44158de02b16d30e8c7c0"
spec = importlib.util.spec_from_file_location("original_publisher", publisher)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
assert module.accepted_receipt(verdict, TARGET) == raw_verdict

repository = HERE / "parser-replay"
repository.mkdir(exist_ok=True)
for path, raw in [(SOURCE, source), (VERDICT, verdict)]:
    destination = repository / path
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(raw)
command("git", "init", "--quiet", cwd=repository)
command("git", "add", "--", SOURCE, VERDICT, cwd=repository)
command("git", "-c", "user.name=W843 intake validation", "-c",
        "user.email=tharunekam@users.noreply.github.com", "commit", "--quiet",
        "-m", "Validate the exact accepted R2 archive inputs", cwd=repository)
revision = command("git", "rev-parse", "HEAD", cwd=repository)
candidate = module.archive_candidate(
    repository, revision, ARCHIVE, TARGET, SOURCE, sha256(source).hexdigest(),
    VERDICT, sha256(verdict).hexdigest(),
)
assert candidate["source"] == source
assert candidate["prerequisite_path"] == raw_verdict["prerequisite"]
selected = list(module.check_inputs([candidate], {
    raw_verdict["prerequisite"]: "3ad861c296e3426a8c942e8afb679f5a3dd6c247",
}))
assert len(selected) == 1 and selected[0]["path"] == TARGET

result = {
    "target": TARGET,
    "source": SOURCE,
    "source_git_blob": git_id(source),
    "source_bytes": len(source),
    "source_sha256": sha256(source).hexdigest(),
    "receipt": VERDICT,
    "receipt_git_blob": git_id(verdict),
    "receipt_sha256": sha256(verdict).hexdigest(),
    "publisher_git_blob": git_id(publisher.read_bytes()),
    "original_publisher_archive_candidate": "accepted",
    "original_publisher_check_inputs": "selected with canonical prerequisite",
    "scope": "The original accepted verdict admits this exact source to the existing publisher intake. Its new canonical stock recheck remains the publisher's next operation.",
}
(HERE / "parser-replay.json").write_text(json.dumps(result, indent=2) + "\n")
(HERE / "Reduction.lean").write_bytes(source)
(HERE / "original-verdict.json").write_bytes(verdict)
print(json.dumps(result))
