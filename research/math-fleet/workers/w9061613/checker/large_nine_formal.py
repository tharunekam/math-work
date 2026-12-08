"""Compile the full registered n>=30 nine-hole theorem from the authenticated finite shards."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

project = Path.cwd()
formal = project / "formal"
results = project / "results"
results.mkdir(exist_ok=True)
worker = project / "evidence/research/math-fleet/workers/w9061613"
external = project / "geometry-input/research/math-fleet/workers/w9061613/signed-colors/finite18"
head = os.environ["GITHUB_SHA"]
version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=formal,
                                  text=True, encoding="utf-8").strip()
if "4.33.1" not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
    raise ValueError("wrong native kernel")
packages = sorted((project / "incoming").glob("A214294-large9-*"))
expected = {"common","direct"} | {f"pages-{i}" for i in range(8)}
if {p.name.removeprefix("A214294-large9-") for p in packages} != expected:
    raise ValueError("incomplete shard set")
seen = set()
for p in packages:
    record = json.loads((p / "objects.json").read_text(encoding="utf-8"))
    complete = json.loads((p / "kernel.json").read_text(encoding="utf-8"))
    if not complete["complete"] or record["head"] != head or record["version"] != version:
        raise ValueError("invalid prior native receipt at " + p.name)
    if any(row.get("exit") != 0 for row in complete["modules"].values()):
        raise ValueError("nonzero prior kernel receipt")
    for name, digest in record["objects"].items():
        source = p / "objects" / name
        if name in seen or Path(name).name != name or sha256(source.read_bytes()).hexdigest() != digest:
            raise ValueError("invalid or duplicate object from " + p.name)
        seen.add(name)
        shutil.copyfile(source, formal / name)
if not {"DoubleAll.olean", "DoubleShapes.olean", "FrontierBlocks.olean",
        *(f"FrontierPage{i:02d}.olean" for i in range(33))} <= seen:
    raise ValueError("declared certificate objects are missing")

report = {"commit":head, "lean":version, "modules":{}, "complete":False}
allow = {"propext","Classical.choice","Quot.sound"}
blocked = re.compile(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b")
def compile_one(source, name, upstream=False):
    target = formal / (name + ".lean")
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, target)
    text = source.read_text(encoding="utf-8")
    if not upstream and blocked.search(text):
        raise ValueError("disallowed source token in " + name)
    required = [line.removeprefix("#print axioms ").strip() for line in text.splitlines()
                if line.startswith("#print axioms ")] if not upstream else []
    command = ["lake","env","lean","-j1"]
    if not upstream:
        command.append("-DwarningAsError=true")
    command += ["--json","-o",name + ".olean",name + ".lean"]
    start = time.monotonic()
    completed = subprocess.run(command, cwd=formal, text=True, encoding="utf-8", capture_output=True)
    elapsed = round(time.monotonic()-start,3)
    output = completed.stdout + completed.stderr
    row = {"command":command,"exit":completed.returncode,"seconds":elapsed,
           "sha256":sha256(source.read_bytes()).hexdigest(),"stdout":completed.stdout,"stderr":completed.stderr}
    report["modules"][name] = row
    (results / "kernel.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print(f"{name}: exit {completed.returncode}, {elapsed} seconds",flush=True)
    print(output,end="",flush=True)
    if completed.returncode != 0:
        raise ValueError("Lean failed in " + name)
    if upstream:
        return
    audits = {}
    for line in output.splitlines():
        try:
            item = json.loads(line)
        except json.JSONDecodeError:
            if line.strip():
                raise ValueError("unexpected native output in " + name)
            continue
        if item.get("severity") in {"warning","error"}: raise ValueError(str(item))
        data = str(item.get("data","")).strip()
        deps = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",data)
        empty = re.fullmatch(r"'([^']+)' does not depend on any axioms",data)
        if deps or empty:
            declaration = (deps or empty).group(1)
            uses = {x.strip() for x in deps.group(2).split(",") if x.strip()} if deps else set()
            if declaration in audits or not uses <= allow:
                raise ValueError("invalid axiom audit for " + declaration)
            audits[declaration] = sorted(uses)
    if not set(required) <= audits.keys():
        raise ValueError("missing printed kernel audit in " + name)
    row["axioms"] = audits

upstream = project / "upstream"
compile_one(upstream / "statements/oeis-a214294.lean", "OMAStatements/S_oeis_a214294", upstream=True)
compile_one(upstream / "reductions/oeis-a214294.R2.lean", "OMAReductions/R_oeis_a214294_R2", upstream=True)
groups = [
    (worker, ["SideRanges","SixCertificates","ConstrainedCases","NineHoles","Zones","Physical","Gap"]),
    (external, ["SectorEncoding","SectorGeometry"]),
    (worker / "official", ["BoardCorners","PhysicalSweep","SweepMasks","AnchoredMasks",
        "AnchorStep","PhysicalBand","ActualFrontier","RectangularSector","ReflectActive","PhysicalSeam",
        "OrdinaryEdge","PackingSymmetries","CornerFrames","PhysicalDouble","RegisteredZones",
        "ClassifiedCorner","Perpendicular","LargeNine"]),
    (worker / "nine/envelope", ["FrontierAll"]),
    (worker / "official", ["LargeNineComplete"]),
]
for folder,names in groups:
    for name in names:
        compile_one(folder / (name + ".lean"), name)
if "PentominoPhysicalZones.registered_nine_large" not in report["modules"]["LargeNineComplete"]["axioms"]:
    raise ValueError("the final registered declaration was not audited")
report["complete"] = True
(results / "kernel.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
