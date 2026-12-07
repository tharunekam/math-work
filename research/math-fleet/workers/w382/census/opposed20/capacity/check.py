"""Rebuild and audit the opposed-half encoding source and its interval-capacity extension."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

here = Path(__file__).resolve().parent
worker = here.parents[2]
build, prior, executable = (Path(value).resolve() for value in sys.argv[1:4])
build.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(worker / "census"))
from native_project import configure

stock, version, _ = configure(build, prior, executable)
requested = sys.argv[4] if len(sys.argv) > 4 else "CentralWindowCNF"
records = []
sources = {}
checked = set()
visiting = set()
stage_folders = [here.parent, worker / "census", worker / "lean", worker / "boundary", worker / "census" / "witnesses"]
exports = {
    "OpposedCNF": ["embed_eval", "point_value", "clause_sound", "eval_permutation",
                  "incompatible_of_unsat"],
    "CapacityClause": ["capacity_clause", "normalized_capacity_clause"],
    "OpposedCapacityCNF": ["clause_sound", "incompatible_of_unsat"],
}
namespaces = {
    "OpposedCNF": "OpposedCNF",
    "CapacityClause": "CatalogueCNF",
    "OpposedCapacityCNF": "OpposedCapacityCNF",
}

if requested == "MidpointBounds":
    mid = worker / "census" / "midpoint-eight"
    stage_folders.extend([mid, worker/"census/sharp-fibres", worker/"census/balanced21/border-kernel"])
    evidence = json.loads((mid/"physical.json").read_bytes())
    exports = {"MidpointPacking":["absent_in_conflict","upper"],
               "MidpointClass":["classify","seven_of_exclusions"],
               "MidpointBounds":["assemble"]}
    namespaces = {"MidpointPacking":"MidpointPacking","MidpointClass":"MidpointEight",
                  "MidpointBounds":"MidpointEight"}
    for item in evidence["left_counts"]:
        if not item["left_words"]:
            continue
        core = str(item["core"])
        module = "MidpointCore"+core
        exports[module] = ["capacity"+str(w) for w in item["left_words"]] + ["excluded"]
        namespaces[module] = "MidpointEight.C"+core
elif requested in {"SevenHeavyBounds", "SevenJoint"}:
    heavy = worker / "census/midpoint-seven/heavy-left"
    stage_folders.extend([heavy / "lean", worker/"census/midpoint-eight",
                          worker/"census/sharp-fibres", worker/"census/balanced21/border-kernel"])
    exports = {"MidpointPacking": ["absent_in_conflict", "upper"]}
    namespaces = {"MidpointPacking": "MidpointPacking"}
    seen = set()
    pairs = 0
    for part in sorted(heavy.glob("part-*.json")):
        for row in json.loads(part.read_bytes())["roots"]:
            core = row["core"]
            assert core not in seen
            seen.add(core)
            words = [x["left"] for x in row["cases"]]
            pairs += len(words)
            if words:
                name = "SevenHeavy"+str(core)
                exports[name] = ["capacity"+str(w) for w in words]+["excluded"]
                namespaces[name] = "SevenHeavy.C"+str(core)
    assert len(seen) == 224 and pairs == 257 and len(exports) == 64
    if requested == "SevenJoint":
        support = worker / "census/midpoint-seven/support-catalogues"
        stage_folders.append(support / "lean")
        project = json.loads((support / "projection.json").read_bytes())
        assert len(project["children"]) == 224 and project["sources"] == 78
        for idx in range(14):
            name = "SevenProjection"+f"{idx:02d}"
            exports[name] = ["covers"+str(r["core"]) for r in project["children"][idx*16:idx*16+16]]
            namespaces[name] = "SevenProjection"
        for module, names in [("SevenProjection",["restrict"]),("SevenClass",["classify"]),
                              ("SevenJoint",["exclude_of_sources"])]:
            exports[module] = names
            namespaces[module] = "SevenProjection"
elif requested == "SharpWitnesses":
    exports = {"SharpWitnesses": ["examples"]}
    namespaces = {"SharpWitnesses": "SharpWitnesses"}
elif requested in {"CentralWindowCNF","WindowFormula"}:
    exports["CentralWindowCNF"] = ["preceding_bound", "clause_sound", "incompatible_of_unsat"]
    namespaces["CentralWindowCNF"] = "CentralWindowCNF"
    if requested == "WindowFormula":
        stage_folders.append(Path(sys.argv[5]).resolve())
        exports["WindowCertificate"] = ["page","append","exclude"]
        exports["WindowFormula"] = ["coverage","exclusion"]
        namespaces["WindowCertificate"] = "WindowCertificate"
        namespaces["WindowFormula"] = "WindowFormula"
elif requested != "OpposedCapacityCNF":
    raise ValueError("Unknown audit target "+requested)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def process(working, log, *arguments):
    command = [str(executable), "-DwarningAsError=true", "-M4096", *arguments]
    target = working / arguments[arguments.index("-o") + 1] if "-o" in arguments else None
    if target is not None:
        target.unlink(missing_ok=True)
    source = working / arguments[-1]
    start = time.monotonic()
    code = None
    timeout = False
    with log.open("w", encoding="utf-8", newline="\n") as stream:
        try:
            code = subprocess.run(command, cwd=working, env=os.environ | {"LEAN_PATH": str(working)},
                                  stdout=stream, stderr=subprocess.STDOUT, timeout=1800).returncode
        except subprocess.TimeoutExpired:
            timeout = True
    result = {
        "source_commit":os.environ["GITHUB_SHA"], "run_id":os.environ["GITHUB_RUN_ID"],
        "module":source.stem, "compiler":version, "command":command,
        "source_sha256":digest(source.read_bytes()), "exit_status":code,
        "timed_out":timeout, "seconds":time.monotonic()-start,
        "stdout":log.read_text(encoding="utf-8"),
    }
    if target is not None and target.is_file():
        result.update(object_bytes=target.stat().st_size, object_sha256=digest(target.read_bytes()))
    result["accepted"] = code == 0 and (target is None or result.get("object_bytes", 0) > 64)
    records.append(result)
    log.with_suffix(".execution.json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print("W382_CAPACITY_RESULT "+json.dumps(result), flush=True)
    if not result["accepted"]:
        raise RuntimeError("Kernel process failed for "+source.name)

stock.checked_process = process

def compile_module(name):
    if name == "Std" or name in checked:
        return
    if name in visiting:
        raise ValueError("Cyclic source import at "+name)
    visiting.add(name)
    path = build / (name+".lean")
    if name in stock.BASE:
        _, content = stock.pinned_input(name, prior)
    else:
        candidates = [folder/path.name for folder in stage_folders if (folder/path.name).is_file()]
        assert candidates, name
        content = candidates[0].read_bytes()
        assert all(p.read_bytes()==content for p in candidates), name
    path.write_bytes(content)
    sources[name] = digest(content)
    for dependency in stock.imports(path):
        compile_module(dependency)
    stock.kernel(build, name)
    checked.add(name)
    visiting.remove(name)

compile_module(requested)
targets = [(name,"Erdos142Interval90."+namespaces[name]+"."+decl)
           for name, declarations in exports.items() for decl in declarations]
axioms = stock.audit(build, "Audit"+requested, targets)
assert set(axioms) == {name for _,name in targets}
receipt = {
    "source_commit":os.environ["GITHUB_SHA"], "run_id":os.environ["GITHUB_RUN_ID"],
    "compiler":version, "modules":sources, "processes":records, "axioms":axioms,
    "exit_status":0, "full_formula_refuted":False, "global_upper_40_accepted":False,
}
(build/(requested+"-complete.json")).write_text(json.dumps(receipt,indent=2)+"\n", encoding="utf-8")
print("W382_CAPACITY_COMPLETE "+json.dumps({"axioms":axioms,"exit_status":0}), flush=True)
