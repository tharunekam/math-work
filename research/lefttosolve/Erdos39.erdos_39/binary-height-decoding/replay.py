"""Rebuild the accepted Sidon encoding and the deletion inequality using Lean 4.33.1."""
from argparse import ArgumentParser
from graphlib import TopologicalSorter
from hashlib import sha1, sha256
from pathlib import Path
import json
import os
import re
import shlex
import shutil
import subprocess
from zipfile import ZipFile

parser = ArgumentParser(description=__doc__)
parser.add_argument("kernel", type=Path)
parser.add_argument("evidence", type=Path)
args = parser.parse_args()
here = Path(__file__).resolve().parent
out = args.evidence.resolve()
if out.exists() and any(out.iterdir()):
    parser.error("choose a new evidence directory")
out.mkdir(exist_ok=True, parents=True)
kernel = args.kernel.resolve()
version = subprocess.check_output([str(kernel), "--version"], text=True)
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version and "4.33.1" in version
(out/"lean-version.txt").write_text(version)
official = json.loads((here/"binary-height-receipt.json").read_text())
artifact = here/"original-kernel.zip"
assert sha256(artifact.read_bytes()).hexdigest() == official["artifact_sha256"]
with ZipFile(artifact) as archive:
    assert set(archive.namelist()) == set(official["members"])
    for name, signature in official["members"].items():
        assert sha256(archive.read(name)).hexdigest() == signature
    for name, receipt in official["modules"].items():
        source = (here/"sources"/(name+".lean")).read_bytes()
        assert source == archive.read("evidence/src/"+name+".lean")
        assert sha256(source).hexdigest() == receipt["source_sha256"]
weighted = (here/"sources/E39WeightedDeletion.lean").read_bytes()
assert sha1(b"blob "+str(len(weighted)).encode()+b"\0"+weighted).hexdigest()=="1c4cba2d895fb210d992a046cf58b7825a012c4f"
extra = {"E39WeightedDeletion": json.loads((here/"weighted-deletion-receipt.json").read_text())}
for name in ["E39GapDeletion", "E39RowGap"]:
    source = (here/"sources"/(name+".lean")).read_bytes()
    extra[name] = json.loads((here/(name+"-receipt.json")).read_text())
    assert sha1(b"blob "+str(len(source)).encode()+b"\0"+source).hexdigest() == extra[name]["source_blob"]
modules = set(official["modules"]) | set(extra)
graph = {}
for name in sorted(modules):
    src = here/"sources"/(name+".lean")
    shutil.copyfile(src, out/(name+".lean"))
    dependencies = re.findall(r"(?m)^\s*(?:(?:public|meta)\s+)*import\s+(\w+)", src.read_text())
    graph[name] = set(dependencies) & modules
allowed = {"propext", "Classical.choice", "Quot.sound"}
reports = {}
for name in TopologicalSorter(graph).static_order():
    command = [str(kernel), "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json", "-o", name+".olean", name+".lean"]
    (out/(name+".command")).write_text("LEAN_PATH=. "+shlex.join(command)+"\n")
    with (out/(name+".stdout")).open("wb") as stdout, (out/(name+".stderr")).open("wb") as stderr:
        rc = subprocess.run(command, cwd=out, env={**os.environ,"LEAN_PATH":"."}, stdout=stdout, stderr=stderr).returncode
    (out/(name+".exit")).write_text(str(rc)+"\n")
    assert rc == 0 and not (out/(name+".stderr")).read_bytes(), name
    messages = [json.loads(line) for line in (out/(name+".stdout")).read_text().splitlines()]
    for msg in messages:
        assert msg["severity"] == "information", msg
        match = re.search(r"depends on axioms: \[([^\]]*)\]",msg["data"])
        assert "does not depend on any axioms" in msg["data"] or (match and set(match[1].split(", ")) <= allowed), msg
    reports[name] = [msg["data"] for msg in messages]
    original = official["modules"].get(name) or extra[name]
    expected = [json.loads(line)["data"] for line in original["stdout"].splitlines()]
    assert reports[name] == expected, name
assert sum(map(len,reports.values())) == 24
(out/"axioms.json").write_text(json.dumps(reports,indent=2)+"\n")
print("14 modules and 24 axiom reports verified")
