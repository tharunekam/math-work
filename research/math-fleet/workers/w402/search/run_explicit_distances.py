"""Reproduce the exact graph encodings and check their ordinary Lean kernel proofs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

from packed_tables import pack_tables
from paired_distance import prepare
from run_native_nine import run_command, write_json
from run_packed_benchmark import axiom_audit


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def stage(worker, work, manifest):
    original = work / "original"
    original.mkdir(parents=True, exist_ok=True)
    mf = worker / "checker/explicit-positions.json"
    for distance in manifest["scheduled"]:
        if distance == 9:
            base = worker / "paired-nine/PairedNine.lean"
        else:
            record, _ = prepare(worker, original, distance)
            base = original / (record["module"] + ".lean")
        recoded = original / ("Recoded" + str(distance) + ".lean")
        archive = worker / ("search/certificates/near-distance" + str(distance) + ".json.gz")
        subprocess.run(["node", worker / "search/direct_positions.mjs", base, archive,
                        recoded, mf, str(distance)], check=True, timeout=600)
        packed, _ = pack_tables(recoded.read_bytes().decode("utf-8"))
        source_meta = next(x for x in manifest["numerical_sources"] if x["distance"] == distance)
        if digest(packed.encode()) != source_meta["direct_packed_sha256"]:
            raise ValueError("packed table source differs")
        if not packed.startswith("import PairedCore\n"):
            raise ValueError("unexpected dependency for the scheduled cases")
        packed = packed.replace("import PairedCore\n", "import ExplicitGraphCore\n", 1)
        old = "sharedRanklessActions i r.pivot r.neighborhoods r.seen"
        if packed.count(old) != 1:
            raise ValueError("unexpected action constructor")
        packed = packed.replace(old, old.replace("r.neighborhoods r.seen", "r.neighborhoods r.matrix r.seen"))
        target = next(x for x in manifest["targets"] if x["distance"] == distance)
        raw = packed.encode()
        name = "ExplicitDistance" + str(distance)
        if digest(raw) != target["sha256"] or len(raw) != target["bytes"]:
            raise ValueError("changed regenerated distance theorem")
        if raw != (worker / "explicit" / (name + ".lean")).read_bytes():
            raise ValueError("stored distance theorem differs from regeneration")
        (work / (name + ".lean")).write_bytes(raw)
    sources = {**manifest["compiled_graph_helper_sources"], "ExplicitGraphCore": manifest["explicit_generic_source_sha256"]}
    for name, sha in sources.items():
        location = "explicit" if name == "ExplicitGraphCore" else "lean"
        raw = (worker / location / (name + ".lean")).read_bytes()
        if digest(raw) != sha:
            raise ValueError("helper digest mismatch: " + name)
        (work / (name + ".lean")).write_bytes(raw)


def run(worker, work, mathlib, lean_bin):
    logs = work / "receipts"
    logs.mkdir(parents=True, exist_ok=True)
    manifest = json.loads((worker / "checker/explicit-positions.json").read_bytes())
    stage(worker, work, manifest)
    suffix = ".exe" if os.name == "nt" else ""
    lean, lake = (lean_bin / (name + suffix) for name in ("lean", "lake"))
    env = dict(os.environ)
    env["PATH"] = str(lean_bin) + os.pathsep + env["PATH"]
    version = subprocess.check_output([lean, "--version"], env=env).decode()
    revision = subprocess.check_output(["git","rev-parse","HEAD"], cwd=mathlib).decode().strip()
    if "4.33.1," not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("unexpected compiler")
    if revision != "0df444a360eaa60ab8c11dca51a86af692955474":
        raise ValueError("unexpected Mathlib revision")
    context = {"lean_version":version,"mathlib":revision,"worker":subprocess.check_output(
        ["git","rev-parse","HEAD"],cwd=worker).decode().strip(),"full_graph_theorem":False}
    write_json(logs / "context.json",context)
    print("W402_EXPLICIT_CONTEXT " + json.dumps(context,sort_keys=True),flush=True)
    imports = re.findall(r"^import (Mathlib\.\S+)$", (work / "ExplicitGraphCore.lean").read_text(encoding="utf-8"),re.M)
    if not imports:
        raise ValueError("missing Mathlib graph imports")
    status = run_command([lake,"exe","cache","get",*imports], mathlib, logs / "cache.log",1800,env)
    if status:
        return status
    python = "python" if os.name == "nt" else "python3"
    installed = subprocess.check_output(
        [lake,"env",python,"-c","import os;print(os.environ['LEAN_PATH'])"],cwd=mathlib,env=env).decode().strip()
    env["LEAN_PATH"] = str(work) + os.pathsep + installed

    def compile_one(module, timeout, declarations):
        log = logs / (module + ".log")
        status = run_command([lean,"-j1","-o",module + ".olean",module + ".lean"],work,log,timeout,env)
        result = {"module":module,"source_sha256":digest((work / (module + ".lean")).read_bytes()),
                  "command":json.loads(log.with_suffix(".command.json").read_bytes()),"exit":status,"accepted":False}
        if status == 0:
            try:
                content = log.read_bytes().decode("utf-8",errors="replace")
                if re.search(r"(?im)^.*?warning:",content):
                    raise ValueError("unexpected warning")
                result["axioms"] = {name:axiom_audit(content,name) for name in declarations}
                result["olean_sha256"] = digest((work / (module + ".olean")).read_bytes())
                result["accepted"] = True
            except ValueError as error:
                result["audit_error"] = str(error)
        write_json(logs / (module + ".receipt.json"),result)
        print("W402_EXPLICIT_RESULT " + json.dumps(result,sort_keys=True),flush=True)
        return result["accepted"]

    for module in ("BitParallelReach","BitTriangle","ExplicitGraphCore"):
        if not compile_one(module,1800,[]):
            return 1
    accepted = []
    for d in manifest["scheduled"]:
        target = next(x for x in manifest["targets"] if x["distance"] == d)
        accepted.append(compile_one("ExplicitDistance" + str(d),1800,[target["full_target"]]))
    return 0 if all(accepted) else 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("worker","work","mathlib","lean_bin"):
        parser.add_argument(name,type=Path)
    args = parser.parse_args()
    raise SystemExit(run(args.worker.resolve(),args.work.resolve(),args.mathlib.resolve(),args.lean_bin.resolve()))
