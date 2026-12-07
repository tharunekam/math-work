"""Import the 70 accepted erasure pages and check their physical 21+20 projection."""
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from zipfile import ZipFile

here = Path(__file__).resolve().parent
work = Path(sys.argv[1]).resolve()
work.mkdir(parents=True, exist_ok=True)
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert version == "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"
repo = "tharunekam/math-work"
assert os.environ["GITHUB_REPOSITORY"] == repo
origin = "564efd874a76d7981ebb97a96c59ea371a70eb73"
archive_id, run, job = 16080447494, 47731023025, 146340184019
expected = "968e26ea4bc304cf9bdf70f76ae8d27f7dd2a454160007c6cb66b5ea0b020596"
def api(p):
    return subprocess.check_output(["gh", "api", f"repos/{repo}/{p}"])
def digest(data):
    return sha256(data).hexdigest()
meta = json.loads(api(f"actions/artifacts/{archive_id}"))
assert meta["workflow_run"]["id"] == run and meta["workflow_run"]["head_sha"] == origin
assert meta["size_in_bytes"] == 5430223 and meta["digest"] == "sha256:" + expected and not meta["expired"]
original_job = json.loads(api(f"actions/jobs/{job}"))
assert original_job["run_id"] == run and original_job["conclusion"] == "success"
raw = api(f"actions/artifacts/{archive_id}/zip")
assert len(raw) == 5430223 and digest(raw) == expected
standards = {"propext", "Quot.sound", "Classical.choice"}
pages = [f"CrossingPage{i:02d}" for i in range(70)]
records = {}
with ZipFile(BytesIO(raw)) as z:
    names = z.namelist()
    assert len(names) == len(set(names)) and z.testzip() is None
    def read(path):
        options = [p for p in names if p == path or p.endswith("/" + path)]
        assert len(options) == 1, path
        return z.read(options[0])
    assert read("kernel/worker-commit.txt").decode().strip() == origin
    assert read("kernel/lean-version.txt").decode().strip() == version
    indices = []
    for name in ["IntervalSearch", "CrossingData", "CrossingErasure", *pages, "BalancedErasureCatalogue"]:
        stem = ("checked/" if name in pages or name == "BalancedErasureCatalogue" else "kernel/") + name
        source, obj = read(stem + ".lean"), read(stem + ".olean")
        assert len(obj) > 64
        record = {"source_sha256": digest(source), "object_sha256": digest(obj)}
        if stem.startswith("checked/"):
            r = json.loads(read(stem + ".json"))
            assert r["exit_status"] == 0 and not r["stderr"] and r["compiler"] == version
            assert r["hash"] == digest(source) and r["olean_sha256"] == digest(obj)
            assert all(set(a) <= standards for a in r["axioms"].values())
            if name in pages:
                indices.extend(range(*r["extra"]))
            else:
                assert r["extra"] == "89f9cc97d12dcd68e6a91865857a2879314e2be32be27e80ccde77356d9a3be4"
                assert "Erdos142Interval90.CrossingData.after_one_deletion" in r["axioms"]
                (work / "accepted-parent.json").write_bytes(read(stem + ".json"))
        records[name] = record
        (work / (name + ".lean")).write_bytes(source)
        (work / (name + ".olean")).write_bytes(obj)
    assert indices == list(range(4433))

commands = []
for name in ("ErasedProjection", "CountErasedProjection"):
    source = here / (name + ".lean")
    assert not re.search(rb"\b(sorry|admit|sorryAx|native_decide|implemented_by)\b|^\s*(axiom|unsafe)\s", source.read_bytes(), re.M)
    shutil.copyfile(source, work / source.name)
    cmd = ["lean", "-j1", "-M6144", "-s", "524288", "-DwarningAsError=true", "-o", name + ".olean", source.name]
    logfile = work / (name + ".log")
    (work / (name + ".command.json")).write_text(json.dumps(cmd) + "\n")
    with logfile.open("wb") as log:
        result = subprocess.run(cmd, cwd=work, env=os.environ | {"LEAN_PATH": str(work)},
                                stdout=log, stderr=subprocess.STDOUT, timeout=5400)
    output = logfile.read_text()
    print(output, flush=True)
    assert result.returncode == 0 and not re.search(r"(?m)\b(error|warning):", output)
    expected_names = set(re.findall(r"^#print axioms (\w+)$", source.read_text(), re.M))
    audits = {}
    for row in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", output):
        ds = sorted(s.strip() for s in (row[2] or "").split(",") if s.strip())
        assert set(ds) <= standards
        audits[row[1].split(".")[-1]] = ds
    assert expected_names == set(audits)
    commands.append({"command": cmd, "source_sha256": digest(source.read_bytes()), "stdout": output, "exit_status": result.returncode,
                     "object_sha256": digest((work / (name + ".olean")).read_bytes()), "axioms": audits})
    (work / (name + ".receipt.json")).write_text(json.dumps(commands[-1], indent=2) + "\n")
receipt = {"compiler": version, "source": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
           "parent_archive": archive_id, "parent_sha256": expected, "restored": records, "checks": commands}
(work / "projection-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
