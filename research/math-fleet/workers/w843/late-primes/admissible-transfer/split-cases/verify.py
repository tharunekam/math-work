"""Replay the two normalized certificate frontiers and compile the canonical gap inequalities."""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
import json
import os
import re
import runpy
import shutil
import subprocess
import sys

late, out = (Path(arg).resolve() for arg in sys.argv[1:])
component = late / "admissible-components"
base = late / "admissible-transfer/split-cases"
manifest = json.loads((base / "manifest.json").read_bytes())
runtime = json.loads((out / "runtime.json").read_bytes())
allowed = {"propext", "Classical.choice", "Quot.sound"}
compile_module = runpy.run_path(str(late / "admissible-transfer/check.py"))["compile_module"]
base_archive = json.loads((late / "power-packets/accepted-two-platforms.json").read_bytes())
expected = base_archive["originals"][1]["kernel_receipts"]
work = Path(os.environ["RUNNER_TEMP"]) / "w843-split-transfers"
work.mkdir()
shared = out / "shared"
shared.mkdir()
summary = {"worker": os.environ["GITHUB_SHA"], "runtime": runtime, "cases": {}, "complete": False}

def digest(data):
    return sha256(data).hexdigest()

def save():
    (out / "transfers.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

def gh(path):
    return subprocess.check_output(["gh", "api", "repos/tharunekam/math-work/" + path])

def restore(gap, root, build, receipts):
    case = f"Case{gap}"
    spec = json.loads((root/"inputs.json").read_bytes())
    for packet in spec["archives"]:
        aid = str(packet["artifact"])
        remote = json.loads(gh("actions/artifacts/"+aid))
        assert remote["digest"]=="sha256:"+packet["sha256"]
        assert (remote["workflow_run"]["id"],remote["workflow_run"]["head_sha"])==(packet["run"],packet["commit"])
        binary = gh("actions/artifacts/"+aid+"/zip")
        assert len(binary)==packet["bytes"] and digest(binary)==packet["sha256"]
        with ZipFile(BytesIO(binary)) as z:
            if z.testzip() is not None: raise ValueError("CRC failure")
            original = json.loads(z.read("kernel.json"))
            assert original["worker_commit"]==packet["commit"] and original["gap"]==gap
            if "prerequisite" in original:
                assert original["prerequisite"]["artifact"]==spec["archives"][0]["artifact"]
                assert "timed out" in original["error"]
            for name,record in original["modules"].items():
                if record.get("exit")!=0: continue
                src = z.read("sources/"+name+".lean")
                assert record.get("stderr","")=="" and digest(src)==record["source_sha256"]
                assert "sorryAx" not in record.get("stdout","") and "warning:" not in record.get("stdout","")
                assert all(set(xs)<=allowed for xs in record["axioms"].values())
                objs = record.get("objects",{})
                assert name+".olean" in objs
                for file,expected in objs.items():
                    assert Path(file).name==file and file.startswith(name+".olean")
                    data = z.read("objects/"+file)
                    assert digest(data)==expected
                    dest=build/file
                    if dest.exists() and dest.read_bytes()!=data: raise ValueError("inconsistent object "+file)
                    dest.write_bytes(data)
                receipts["restored"][name] = {"artifact":int(aid),"source_sha256":digest(src),"objects":objs,"axioms":record["axioms"]}
            if packet==spec["archives"][0]:
                compiler=original["compiler_sha256"]
                version=original["lean_version"]
    partition = json.loads((component / "sliced/generated/manifest.json").read_bytes())
    partition = next(row for row in partition["cases"] if row["gap"] == gap)
    joins = json.loads((component / "joins" / f"case{gap}-modules.json").read_bytes())
    required = {part["module"]: set(part["declarations"]) for part in partition["parts"]}
    required.update({row["module"]: set(row["declarations"]) for row in joins
                     if row["module"].startswith(case + "Join") or row["module"] == case + "Normalized"})
    for module, expected in required.items():
        if module not in receipts["restored"] or set(receipts["restored"][module]["axioms"]) != expected:
            raise ValueError("incomplete original leaf, join or normalized theorem: " + module)
    assert {"Component",case + "Data",case + "Normalized"} <= set(receipts["restored"])
    assert {f"Fleet687.Component.{case}.upper_in_normalized_period"} == set(receipts["restored"][case + "Normalized"]["axioms"])
    receipts["fully_audited_frontier_modules"] = len(partition["parts"])
    receipts["fully_audited_internal_modules"] = partition["internal_nodes"]

    assert compiler == runtime["compiler_sha256"] and version == runtime["lean"]
    core = receipts["restored"]["Component"]["source_sha256"]
    assert digest((component / "kernel/Component.lean").read_bytes()) == core
    return spec

def compile_checked(name, source, objects, report, paths, declarations):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(p) for p in paths] + [os.environ["LEAN_PATH"]]))
    compile_module(name, source, objects, report, env, declarations)
    record = json.loads((report / (name + ".json")).read_bytes())
    if record["stderr"] or "warning:" in record["stdout"]:
        raise ValueError("unexpected warning or diagnostic in " + name)
    prints = len(re.findall(rb"^#print\s+axioms\s+\S+", (source / (name + ".lean")).read_bytes(), re.M))
    output = [line for line in record["stdout"].splitlines() if line.startswith("'")]
    if len(output) != prints or len(declarations) != prints:
        raise ValueError("incomplete declaration audit in " + name)

common_source, common_objects = shared / "sources", shared / "objects"
common_source.mkdir()
common_objects.mkdir()
shared_families = {}
for row in manifest["cases"]:
    gap = row["gap"]
    case = f"Case{gap}"
    root = component / "diameter" / {9: "nine", 10: "ten"}[gap]
    build = work / case
    build.mkdir()
    report = out / case
    report.mkdir()
    source, objects = report / "sources", report / "objects"
    source.mkdir()
    objects.mkdir()
    receipts = {"restored": {}, "complete": False}
    summary["cases"][case] = receipts
    spec = restore(gap, root, build, receipts)
    save()
    current_core = receipts["restored"]["Component"]["objects"]
    identity = tuple(sorted(current_core.items()))
    if identity not in shared_families:
        if shared_families:
            shared = report / "shared"
            shared.mkdir()
            common_source, common_objects = shared / "sources", shared / "objects"
            common_source.mkdir()
            common_objects.mkdir()
        shared_families[identity] = common_objects
        for name in ("TailMatching", "ProgressionTail", "LocalGap", "FourTimesPrime",
                     "WheelComponent", "PacketTransfer", "AdmissibleTransfer"):
            raw = (late / (name + ".lean")).read_bytes()
            local = common_source / (name + ".lean")
            local.write_bytes(raw)
            printed = re.findall(rb"^#print\s+axioms\s+(\S+)", raw, re.M)
            declarations = []
            for token in printed:
                matches = [decl for decl in expected if decl == token.decode() or decl.endswith("." + token.decode())]
                if len(matches) != 1:
                    raise ValueError("ambiguous declaration in original Windows receipt: " + token.decode())
                declarations.append(matches[0])
            compile_checked(name, common_source, common_objects, shared, [common_objects, build], declarations)
    else:
        common_objects = shared_families[identity]
    upper = case + "Upper"
    upper_raw = (root / (upper + ".lean")).read_bytes()
    assert digest(upper_raw) == spec["upper_sha256"]
    (source / (upper + ".lean")).write_bytes(upper_raw)
    paths = [objects, build, common_objects]
    compile_checked(upper, source, objects, report, paths, ["Fleet687.Component." + case + ".upper"])
    module = "Transfer" + str(gap)
    subprocess.run(["node", str(late / "admissible-transfer/export.mjs"), str(gap), str(source)], check=True)
    historical = (source / (module + ".lean")).read_bytes()
    old = ("import " + row["old_import"] + "\n").encode()
    new = ("import " + row["checked_import"] + "\n").encode()
    exact = (base / (module + ".lean")).read_bytes()
    assert historical.count(old) == 1 and historical.replace(old, new, 1) == exact
    assert digest(exact) == row["new_source_sha256"]
    (source / (module + ".lean")).write_bytes(exact)
    compile_checked(module, source, objects, report, paths, [row["theorem"]])
    receipts["complete"] = True
    save()
summary["complete"] = all(case["complete"] for case in summary["cases"].values()) and len(summary["cases"]) == 2
save()
assert summary["complete"]
