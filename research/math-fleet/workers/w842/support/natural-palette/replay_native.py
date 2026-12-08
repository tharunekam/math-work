"""Rebuild the pinned native coloring construction and check its registered conclusion."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import urllib.request

HERE = Path(__file__).resolve().parent
PROJECT = Path("formal").resolve()
RESULT = Path("result").resolve()
RESULT.mkdir(exist_ok=True)
if "W842_NATIVE_LEAN" in os.environ:
    os.environ["PATH"] = str(Path(os.environ["W842_NATIVE_LEAN"]).parent) + os.pathsep + os.environ["PATH"]
    os.environ["LEAN_PATH"] = os.environ["W842_LEAN_PATH"]

def digest(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()

def check(command, entry):
    result = subprocess.run(command, cwd=PROJECT, text=True, encoding="utf-8", capture_output=True, timeout=1100)
    entry.update(command=command, exit_status=result.returncode, stdout=result.stdout, stderr=result.stderr)
    print("+", *command, flush=True)
    print(result.stdout, end="", flush=True)
    print(result.stderr, end="", flush=True)
    (RESULT / "replay.json").write_text(json.dumps(receipt, indent=2) + "\n")
    if result.returncode or result.stderr or "warning:" in result.stdout:
        raise RuntimeError(entry["command"])

sources = json.loads((HERE / "native-sources.json").read_text())
receipt = dict(worker_commit=os.environ["GITHUB_SHA"], canonical=os.environ["CANONICAL"],
               formal=os.environ["FORMAL"], mathlib=os.environ["MATHLIB"], modules=[])
for spec in sources:
    name, rev, path = spec["module"], spec["revision"], spec["path"]
    url = f"https://raw.githubusercontent.com/tharunekam/math-work/{rev}/{path}"
    with urllib.request.urlopen(url, timeout=90) as response:
        data = response.read()
    assert git_blob(data) == spec["blob"], (rev, path, git_blob(data))
    assert not re.search(rb"\b(?:sorry|admit|axiom|implemented_by|unsafe|native_decide)\b", data), path
    (PROJECT / (name + ".lean")).write_bytes(data)
    entry = dict(spec, sha256=digest(data))
    receipt["modules"].append(entry)
    if "W842_NATIVE_LEAN" in os.environ:
        lean = Path(os.environ["W842_NATIVE_LEAN"])
        command = [str(lean), "-j2", "--root=.", "-o", name+".olean", name+".lean"]
    else:
        command = ["lake", "env", "bash", "-c", 'export LEAN_PATH=".:$LEAN_PATH"; exec lean -o "$1.olean" "$1.lean"', "_", name]
    check(command, entry)
    axiom_lists = re.findall(r"depends on axioms: \[([^\]]*)\]", entry["stdout"])
    for axioms in axiom_lists:
        assert set(axioms.split(", ")) <= {"propext","Classical.choice","Quot.sound"}, (name, axioms)
    if name == "AuditIntegration":
        assert len(axiom_lists) == 4, entry
    if name == "RegisteredNative":
        assert len(axiom_lists) == 3, entry
        for theorem in ("not_P_of_avoiding", "registered_gap_family", "registered_gap405000000"):
            assert f"'Erickson.EnumeratedPalette.{theorem}' depends on axioms:" in entry["stdout"], theorem
    if name == "RegisteredRepairs":
        expected = {"registered_four_bands_780971", "registered_rectangle_780972"}
        assert len(axiom_lists) == len(expected), entry
        for theorem in expected:
            assert f"'Erickson.EnumeratedPalette.{theorem}' depends on axioms:" in entry["stdout"], theorem
    entry["olean_sha256"] = digest((PROJECT / (name + ".olean")).read_bytes())
receipt["passed"] = True
(RESULT / "replay.json").write_text(json.dumps(receipt, indent=2) + "\n")
