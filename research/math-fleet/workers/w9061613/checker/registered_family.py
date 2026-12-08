"""Compile the requested registered family and its exact transitive source closure."""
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
external = project / "geometry-input/research/math-fleet/workers/w9061613/signed-colors"
head = os.environ["GITHUB_SHA"]
version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=formal,
                                  text=True, encoding="utf-8").strip()
if "4.33.1" not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
    raise ValueError("wrong native kernel")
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

folders = [worker,worker/"official",worker/"nine",worker/"nine/direct",worker/"nine/envelope",
           worker/"nine/envelope/pages",worker/"ten/direct",worker/"ten/direct/triples/lean",
           worker/"ten/odd",worker/"ten/odd/checks",worker/"ten/odd/short",external,external/"balance",external/"finite18",worker/"finite/side17",external/"finite17",external/"small-nine",external/"small-ten",worker/"finite/sector",worker/"finite/side29",worker/"finite/side30",worker/"ten/zero"]
imports = re.compile(r"^import\s+([^\n]+)$", re.MULTILINE)
indexed = {}
for folder in folders:
    if not folder.is_dir():
        raise ValueError("missing pinned source directory: " + str(folder))
    for source in folder.glob("*.lean"):
        indexed.setdefault(source.stem, []).append(source)
completed = set()
active = set()
def build(name):
    if name in completed:
        return
    if name in active:
        raise ValueError("import cycle in " + name)
    choices = indexed.get(name,[])
    if len(choices) != 1:
        raise ValueError("required module has missing or ambiguous source: " + name + " " + repr(choices))
    source = choices[0]
    active.add(name)
    for line in imports.findall(source.read_text(encoding="utf-8")):
        for dependency in line.split("--",1)[0].split():
            if dependency in indexed:
                build(dependency)
            elif dependency.split(".",1)[0] not in {"Init","Lean","Std","Mathlib","OMAStatements","OMAReductions","FormalConjectures"}:
                raise ValueError("unresolved local dependency: " + dependency)
    compile_one(source,name)
    active.remove(name)
    completed.add(name)
targets = {"ten_all":("RegisteredTenAll","PentominoPhysicalZones.registered_ten"),
           "two_zero":("UniqueTripleZero","PentominoPhysicalZones.unique_triple_zero"),
           "small10":("RegisteredSmallTen","PentominoPhysicalZones.registered_small_ten"),
           "side30":("ThirtyRegistered","PentominoThirty.registered_ten30"),
           "side29":("TwentyNineRegistered","PentominoTwentyNine.registered_eleven29"),
           "nine":("RegisteredNineAll","PentominoPhysicalZones.registered_nine"),
           "side17":("SeventeenRegistered","PentominoSeventeen.Physical.registered_nine17"),
           "ordinary10":("TenOrdinaryFamilies","PentominoPhysicalZones.ordinary_ten_families"),
           "odd":("OddTen","PentominoPhysicalZones.registered_ten_odd")}
module,declaration=targets[sys.argv[1]]
build(module)
if declaration not in report["modules"][module]["axioms"]:
    raise ValueError("missing registered family audit")
report["complete"]=True
(results/"kernel.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
