"""Extract native Lean diagnostics from the original full workflow build output."""
import base64
from datetime import datetime, timezone
import hashlib
from io import BytesIO
import json
import os
from pathlib import Path
import re
import subprocess
from zipfile import ZipFile


def diagnostic_blocks(text):
    lines = text.splitlines()
    blocks = []
    for i, line in enumerate(lines):
        if not re.match(r"^error:|^error\(|^fatal error:|^uncaught exception:|^PANIC ", line, re.I):
            continue
        after = i + 1
        while after < len(lines) and after < i + 80:
            if re.match(r"^(?:error:|warning:|info:|trace:|[✔⚠✖])", lines[after]):
                break
            after += 1
        blocks.append("\n".join(lines[i:after]).rstrip())
    return blocks


def extract():
    repository = os.environ["GITHUB_REPOSITORY"]
    artifact = 15970447770
    route = f"repos/{repository}/actions/artifacts/{artifact}/zip"
    archive = subprocess.check_output(["gh", "api", route])
    report = {"run": 47606330413, "job": 145945644563, "artifact": artifact,
              "archive_bytes": len(archive), "archive_sha256": hashlib.sha256(archive).hexdigest(),
              "observed_at": datetime.now(timezone.utc).isoformat(), "members": {}}
    with ZipFile(BytesIO(archive)) as container:
        for name in container.namelist():
            if Path(name).name not in {"build-3.stdout", "build-4.stdout", "build-3.stderr", "build-4.stderr"}:
                continue
            data = container.read(name)
            blocks = diagnostic_blocks(data.decode("utf-8", errors="replace"))
            report["members"][name] = {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
                                       "diagnostics": blocks}
    assert len(report["members"]) == 4
    assert all(any(len(line) > 60 for line in m["diagnostics"])
               for name, m in report["members"].items() if name.endswith(".stdout"))
    data = (json.dumps(report, indent=2) + "\n").encode()
    results = Path(os.environ["GITHUB_WORKSPACE"]) / "results"
    results.mkdir(exist_ok=True)
    (results / "original-diagnostics.json").write_bytes(data)
    print(data.decode(), flush=True)
    target = "research/math-fleet/workers/w844/alternative/middle-slices/verification/47606330413-full-diagnostics.json"
    payload = {"branch": "research/math-fleet/w844", "message": "A247824 H4: archive actual line-level errors from both full pinned build logs [skip ci]",
               "content": base64.b64encode(data).decode()}
    address = f"repos/{repository}/contents/{target}"
    create = subprocess.run(["gh", "api", "-X", "PUT", address, "--input", "-"], input=json.dumps(payload),
                            text=True, capture_output=True)
    if create.returncode:
        prior = subprocess.check_output(["gh", "api", address + "?ref=research/math-fleet/w844"])
        saved = json.loads(base64.b64decode(json.loads(prior)["content"]))
        assert saved["archive_sha256"] == report["archive_sha256"] and saved["members"] == report["members"]


if __name__ == "__main__":
    extract()
