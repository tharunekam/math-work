"""Read back both original proof archives, checking every compiler log and normalized axiom report."""
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from zipfile import ZipFile

archives = [
    (47656125650, 15999612744, 162538, "2f35c730c4801ae6dd7c923a10061475cad2d343e37e589522d1704325e0306b", 5),
    (47658588662, 16001231481, 164958, "71e6905bf8d205923560cd8db1c4f962fea70440c6c811a3431ec9793c8a8695", 7),
]
out = Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)
repo = os.environ["GITHUB_REPOSITORY"]
for run, artifact, size, digest, count in archives:
    resource = f"repos/{repo}/actions/artifacts/{artifact}"
    metadata = json.loads(subprocess.check_output(["gh", "api", resource]))
    if metadata["workflow_run"]["id"] != run or metadata["digest"] != "sha256:" + digest:
        raise ValueError("original metadata changed")
    payload = subprocess.check_output(["gh", "api", resource + "/zip"])
    if len(payload) != size or sha256(payload).hexdigest() != digest:
        raise ValueError("original ZIP digest differs")
    prefix = out / str(run)
    prefix.mkdir()
    with ZipFile(BytesIO(payload)) as files:
        if files.testzip() is not None:
            raise ValueError("corrupt original ZIP")
        def unique(name):
            matches = [n for n in files.namelist() if n == name or n.endswith("/" + name)]
            if len(matches) != 1:
                raise ValueError("missing or repeated archive member: " + name)
            return files.read(matches[0])
        raw = unique("receipt.json")
        report = json.loads(raw)
        if (report["exit"] != 0 or len(report["axioms"]) != count or len(report["modules"]) != 5
                or report["mathlib"] != "0df444a360eaa60ab8c11dca51a86af692955474"):
            raise ValueError("original verdict differs")
        for entry in report["modules"]:
            name = entry["module"]
            source = unique(name + ".lean")
            log = unique(name + ".log")
            if (entry["exit"] != 0 or sha256(source).hexdigest() != entry["source_sha256"]
                    or sha256(log).hexdigest() != entry["output_sha256"]):
                raise ValueError("original source/log binding differs: " + name)
            (prefix / (name + ".log")).write_bytes(log)
        final_log = unique("InghamWindow.log").decode()
        for name, axioms in report["axioms"].items():
            rows = re.findall("'" + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", final_log)
            if len(rows) != 1 or sorted(a.strip() for a in rows[0].split(",") if a.strip()) != axioms:
                raise ValueError("original wrapped axiom output differs: " + name)
            if set(axioms) - {"propext", "Classical.choice", "Quot.sound"}:
                raise ValueError("unexpected axiom")
        (prefix / "receipt.json").write_bytes(raw)
        status = {"run": run, "artifact": artifact, "zip_sha256": digest,
                  "receipt_sha256": sha256(raw).hexdigest(), "axioms": report["axioms"]}
        print(json.dumps(status, sort_keys=True), flush=True)
