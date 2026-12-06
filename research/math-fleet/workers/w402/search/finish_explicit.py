"""Join verified distance objects with the structural lemmas and the registered quantified statement."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

from run_native_nine import run_command, write_json
from run_packed_benchmark import axiom_audit


def digest(data):
    return hashlib.sha256(data).hexdigest()


def install_distance_objects(packets, work, worker_commit, positions, manifest):
    installed = {}
    receipts = []
    common = {**positions["compiled_graph_helper_sources"],
              "ExplicitGraphCore": positions["explicit_generic_source_sha256"]}
    total_rows = 0
    for distance in manifest["compiled_cases"]:
        matches = list(packets.glob("w402-complete-distance-" + str(distance) + "-*"))
        if len(matches) != 1:
            raise ValueError("missing unique kernel packet for distance " + str(distance))
        archive = matches[0]
        logs = archive / "receipts"
        context = json.loads((logs / "context.json").read_bytes())
        source = next(r for r in positions["targets"] if r["distance"] == distance)
        if (context["source"] != source or context["worker"] != worker_commit or
                manifest["kernel_compiler"] not in context["version"] or context["mathlib"] != manifest["mathlib"]):
            raise ValueError("distance compiler/source mismatch")
        if digest((archive / f"ExplicitDistance{distance}.lean").read_bytes()) != source["sha256"]:
            raise ValueError("original complete theorem bytes differ")
        total_rows += source["rows"]
        prefix = f"ExplicitD{distance}"
        pages = [prefix + "Page" + str(i) for i in range((source["rows"] + 1023) // 1024)]
        if context["pages"] != pages:
            raise ValueError("page partition differs")
        modules = [*common, prefix+"Data", *pages, prefix+"Join"]
        idx = json.loads((logs / "object-files.json").read_bytes())
        for name in modules:
            result = json.loads((logs / (name+".receipt.json")).read_bytes())
            if not result["accepted"] or result["exit"] != 0 or result["command"]["exit"] != 0:
                raise ValueError("unaccepted module " + name)
            if common.get(name, result["source_sha256"]) != result["source_sha256"]:
                raise ValueError("foreign common-module source")
            input_bytes = (archive / (name+".lean")).read_bytes()
            if digest(input_bytes) != result["source_sha256"]:
                raise ValueError("module input SHA-256 mismatch")
            if idx.get(name+".olean") != result["olean_sha256"]:
                raise ValueError("kernel object receipt mismatch")
            for suffix in (".olean", ".olean.private", ".olean.server", ".ir", ".ilean"):
                filename = name + suffix
                item = archive / filename
                if filename not in idx:
                    if item.exists() or suffix == ".olean":
                        raise ValueError("missing object in original receipt: " + filename)
                    continue
                raw = item.read_bytes()
                checksum = digest(raw)
                if idx[filename] != checksum or installed.get(filename, checksum) != checksum:
                    raise ValueError("cross-job object mismatch: " + filename)
                if filename not in installed:
                    (work / filename).write_bytes(raw)
                    installed[filename] = checksum
            (work / (name+".lean")).write_bytes(input_bytes)
            if name == prefix+"Join" and (set(result["axioms"]) != {source["full_target"]} or
                    set(result["axioms"][source["full_target"]]) - {"propext", "Quot.sound", "Classical.choice"}):
                raise ValueError("incomplete exact distance axiom audit")
            receipts.append(result)
    if total_rows != 68805:
        raise ValueError("uncovered short-distance rows")
    return {"rows": total_rows, "modules": receipts, "objects": installed}


def main(worker, canonical, mathlib, packets, work, lean_bin, clustered=False):
    work.mkdir(parents=True, exist_ok=True)
    logs = work / "receipts"
    logs.mkdir(exist_ok=True)
    manifest = json.loads((worker / "checker/explicit-final.json").read_bytes())
    positions = json.loads((worker / "checker/explicit-positions.json").read_bytes())
    if clustered:
        positions["targets"] = json.loads((worker / "checker/clustered-positions.json").read_bytes())["targets"]
    worker_commit = subprocess.check_output(["git","rev-parse","HEAD"],cwd=worker).decode().strip()
    canonical_commit = subprocess.check_output(["git","rev-parse","HEAD"],cwd=canonical).decode().strip()
    if canonical_commit != manifest["canonical"]:
        raise ValueError("unregistered upstream tree")
    raw = (canonical / manifest["parent"]).read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    if blob != manifest["parent_git_blob"]:
        raise ValueError("canonical parent bytes differ")
    gene = raw.decode().split("def H1 : Prop :=\n")[1].split("\n\n")[0]
    if digest(gene.encode()) != manifest["parent_type_sha256"]:
        raise ValueError("registered H1 changed")
    final = (worker / "explicit-final/W402Final.lean").read_bytes()
    if digest(final) != manifest["final_source_sha256"] or (
            "theorem bounded_two_defects :\n" + gene + " := by\n").encode() not in final:
        raise ValueError("exact quantified target mismatch")
    write_json(logs / "distance-imports.json",
               install_distance_objects(packets, work, worker_commit, positions, manifest))

    stages = []
    for d in manifest["short_cases"]:
        target = next(r for r in positions["targets"] if r["distance"] == d)
        name = "ExplicitDistance" + str(d)
        stages.append((name, worker / ("clustered" if clustered else "explicit") / (name+".lean"),
                       target["sha256"], [target["full_target"]]))
    for item in manifest["structure"]:
        name = item["module"]
        stages.append((name, worker / "lean" / (name+".lean"), item["sha256"], []))
    stages.append(("W402Final", worker / "explicit-final/W402Final.lean", manifest["final_source_sha256"],
                   [manifest["declaration"]]))
    math_imports = set()
    for name, source, checksum, _ in stages:
        content = source.read_bytes()
        if digest(content) != checksum or re.search(rb"\b(?:sorry|admit|axiom)\b", content):
            raise ValueError("invalid input " + name)
        (work / (name + ".lean")).write_bytes(content)
        math_imports.update(re.findall(r"^import (Mathlib\.\S+)$", content.decode(), re.M))
    math_imports.update(re.findall(r"^import (Mathlib\.\S+)$", (work/"ExplicitGraphCore.lean").read_text(encoding="utf-8"), re.M))
    env = dict(os.environ)
    env["PATH"] = str(lean_bin) + os.pathsep + env["PATH"]
    suffix = ".exe" if os.name == "nt" else ""
    lean, lake = (lean_bin / (name+suffix) for name in ("lean","lake"))
    version = subprocess.check_output([lean,"--version"],env=env).decode().strip()
    revision = subprocess.check_output(["git","rev-parse","HEAD"],cwd=mathlib).decode().strip()
    if "4.33.1," not in version or manifest["kernel_compiler"] not in version or revision != manifest["mathlib"]:
        raise ValueError("unexpected final compiler or Mathlib")
    context = {"worker":worker_commit,"canonical":canonical_commit,"target_path":manifest["parent"],
               "target_blob":blob,"target_type_sha256":manifest["parent_type_sha256"],"compiler":version,
               "mathlib":revision,"primary_rows":71134,"short_distances":list(range(2,10))}
    write_json(logs/"context.json",context)
    print("W402_FINAL_CONTEXT " + json.dumps(context, sort_keys=True),flush=True)
    if run_command([lake,"exe","cache","get",*sorted(math_imports)],mathlib,logs/"cache.log",2400,env):
        return 1
    python = "python" if os.name == "nt" else "python3"
    path = subprocess.check_output([lake,"env",python,"-c","import os;print(os.environ['LEAN_PATH'])"],
                                   cwd=mathlib,env=env).decode().strip()
    env["LEAN_PATH"] = str(work) + os.pathsep + path
    for name, _, checksum, exports in stages:
        log = logs / (name + ".log")
        status = run_command([lean,"-j1","-o",name+".olean",name+".lean"],work,log,1800,env)
        result = {"module":name,"source_sha256":checksum,"exit":status,"accepted":False,
                  "command":json.loads(log.with_suffix(".command.json").read_bytes())}
        if status == 0:
            try:
                text = log.read_bytes().decode("utf-8", errors="replace")
                if re.search(r"(?im)^.*?warning:", text):
                    raise ValueError("unexpected warning")
                result["axioms"] = {n:axiom_audit(text,n) for n in exports}
                result["olean_sha256"] = digest((work/(name+".olean")).read_bytes())
                result["accepted"] = True
            except ValueError as error:
                result["audit_error"] = str(error)
        write_json(log.with_suffix(".receipt.json"),result)
        print("W402_FINAL_RESULT " + json.dumps(result,sort_keys=True),flush=True)
        if not result["accepted"]:
            return 1
    return 0


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("worker","canonical","mathlib","packets","work","lean_bin"):
        p.add_argument(name,type=Path)
    p.add_argument('--clustered',action='store_true')
    a=p.parse_args()
    raise SystemExit(main(a.worker.resolve(),a.canonical.resolve(),a.mathlib.resolve(),a.packets.resolve(),
                          a.work.resolve(),a.lean_bin.resolve(),a.clustered))
