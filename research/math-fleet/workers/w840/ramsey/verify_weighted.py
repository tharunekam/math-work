"""Stage immutable Git blobs, then compile the transitive Ramsey proof imports natively."""
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path.cwd()
STAGE = HERE / "stage"
RESULT = HERE / "results"
FORMAL = HERE / "formal"
BASE = "research/lefttosolve/Erdos77.erdos_77/"
FOLDER = BASE + "checkpoints/binary_local/"
W840 = "research/math-fleet/workers/w840/ramsey/"
OLDER = {"BinaryFibers", "RamseyTripleEnergy", "BinaryGraphCaps", "BinaryBent", "BinaryTripleException"}
EXTERNAL = {"Mathlib", "Std", "Lean", "Init", "Batteries", "Aesop"}
LOCAL = ["RamseyWeightedArithmetic", "RamseyWeightedIncidence", "RamseyWeightedGrid", "RamseyWeightedOrder",
         "RamseyWeightedFortyOne", "RamseyWeightedExponent", "RamseyWeightedNoise", "RamseyWeightedDefects",
         "RamseyDefectTuran", "RamseyWeightedEdgeCost"]

def git(checkout, *args):
    return subprocess.check_output(["git", "-C", str(HERE / checkout), *args])

def locate(name):
    if name in LOCAL:
        return "patch", W840 + name + ".lean"
    if name in {"RamseyCellDensity", "RamseyCellGrid", "RamseyGridRules", "ErdosGridRulesNative", "RamseyCellExponent", "RamseyCellGraph", "RamseyCellSufficient"}:
        return "patch", W840 + "dependencies/" + name + ".lean"
    if name == "Support":
        return "pre", BASE + "Support.lean"
    if name in OLDER:
        return "pre", FOLDER + name + ".lean"
    if name == "RamseyPivotThreshold":
        return "evidence", FOLDER + "pivot-drafts/RamseyPivotThreshold.lean"
    return "evidence", FOLDER + name + ".lean"

def stage():
    STAGE.mkdir(exist_ok=True)
    RESULT.mkdir(exist_ok=True)
    revisions = {folder: git(folder, "rev-parse", "HEAD").decode().strip()
                 for folder in ("patch", "evidence", "pre", "formal")}
    assert revisions == {"patch": os.environ["GITHUB_SHA"],
                         "evidence": "dabd65b62e9c01bb7c8a9b49cbeb9e45ec7d1652",
                         "pre": "afe518111ea702c7d57beedf2217add50a3b6f80",
                         "formal": "9097e2f90e66d2f6244209cb1c07f7120d17ec53"}
    modules = {}
    visiting = set()
    def read(name):
        if name in modules:
            return
        assert name not in visiting, name
        visiting.add(name)
        folder, path = locate(name)
        data = git(folder, "show", "HEAD:" + path)
        oid = git(folder, "rev-parse", "HEAD:" + path).decode().strip()
        assert sha1(f"blob {len(data)}\0".encode() + data).hexdigest() == oid
        corrected = {"RamseyCellDensity": "129127d666d6f7cae9060a770e7873cc5e4e1a78",
                     "RamseyGridPacking": "88f90992f23fc0db394abacbb6e70aea0f91eb44",
                     "RamseyGridRules": "01e6c42bbe401a65b3f30d925696832bac2e1d54",
                     "RamseyCellGrid": "7e4a158fbf4e09e84d2924ea0baaf4d61a95594f"}
        corrected.update({"RamseyCellSufficient": "dbdf168fd0b5d2f01247b71c7c8aaff1657d18df",
                          "ErdosGridRulesNative": "cd3dd24cfb6bc48185e2be9215f101c5c303d3bf",
                          "RamseyCellGraph": "1ee0b3ae777a436aa5a48a404005f4d7a75034c7",
                          "RamseyCellExponent": "a3b2cd4bfead659ffb50af64733cb2963c9c69f4"})
        if name in corrected:
            assert oid == corrected[name]
        source = data.decode()
        dependencies = [n for n in re.findall(r"(?m)^import (\w+)\s*$", source) if n not in EXTERNAL]
        for dependency in dependencies:
            read(dependency)
        audits = re.findall(r"(?m)^#print axioms ([\w.]+)\s*$", source)
        assert audits and len(set(audits)) == len(audits), name
        (STAGE / (name + ".lean")).write_bytes(data)
        modules[name] = {"path": path, "revision": revisions[folder], "blob": oid,
                         "sha256": sha256(data).hexdigest(), "audits": audits, "imports": dependencies}
        visiting.remove(name)
    for module in LOCAL:
        read(module)
    report = {"revisions": revisions, "modules": modules}
    (RESULT / "sources.json").write_text(json.dumps(report, indent=2) + "\n")
    print("Exact transitive modules", list(modules), flush=True)
    print("Audits", sum(len(r["audits"]) for r in modules.values()), flush=True)

def compile_modules():
    frozen = json.loads((RESULT / "sources.json").read_bytes())
    build = RESULT / "olean"
    logs = RESULT / "logs"
    build.mkdir(exist_ok=True)
    logs.mkdir(exist_ok=True)
    lean = os.environ["NATIVE_LEAN"]
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
    lake_path = subprocess.check_output(["lake", "env", sys.executable, "-c", "import os;print(os.environ['LEAN_PATH'])"],
                                        cwd=FORMAL, text=True).strip()
    env = dict(os.environ, LEAN_PATH=str(build) + os.pathsep + lake_path)
    checked = {}
    blocked = {}
    for name, row in frozen["modules"].items():
        missing = [n for n in row["imports"] if n not in checked or not checked[n]["accepted"]]
        if missing:
            blocked[name] = missing
            continue
        source = STAGE / (name + ".lean")
        obj = build / (name + ".olean")
        assert sha256(source.read_bytes()).hexdigest() == row["sha256"]
        cmd = [lean, "-j1", "-DwarningAsError=true"]
        if name in LOCAL:
            cmd += ["-DautoImplicit=false"]
        cmd += ["--json", "--root=" + str(STAGE), "-o", str(obj), str(source)]
        run = subprocess.run(cmd, env=env, cwd=FORMAL, capture_output=True, timeout=1000)
        data = run.stdout + run.stderr
        (logs / (name + ".log")).write_bytes(data)
        audits = {}
        diagnostics = []
        for line in data.decode(errors="replace").splitlines():
            if not line.startswith("{"):
                continue
            message = json.loads(line)
            body = message.get("data", "").strip()
            if message.get("severity") in {"warning", "error"}:
                pos = message.get("pos", {})
                diagnostics.append(f"{name}.lean:{pos.get('line', '?')}:{pos.get('column', '?')}: {body}")
            match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", body)
            if match:
                audits[match[1]] = [x.strip() for x in match[2].split(",") if x.strip()]
            match = re.fullmatch(r"'([^']+)' does not depend on any axioms", body)
            if match:
                audits[match[1]] = []
        okay = (run.returncode == 0 and obj.is_file() and not diagnostics
                and set(audits) == set(row["audits"])
                and all(set(xs) <= {"propext", "Classical.choice", "Quot.sound"} for xs in audits.values()))
        checked[name] = {"accepted": okay, "command": cmd, "exit": run.returncode, "audits": audits,
                         "diagnostics": diagnostics, "source_sha256": row["sha256"],
                         "stdout_sha256": sha256(data).hexdigest(),
                         "olean_sha256": sha256(obj.read_bytes()).hexdigest() if obj.is_file() else None}
        receipt = {"lean_version": version, "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
                   "workflow": os.environ["GITHUB_SHA"], "modules": checked, "all_accepted":
                   len(checked) == len(frozen["modules"]) and all(r["accepted"] for r in checked.values())}
        (RESULT / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
        print(name, "exit", run.returncode, "audits", len(audits), "accepted", okay, flush=True)
        if not okay:
            print("ORIGINAL_LEAN_DIAGNOSTICS", name, json.dumps(diagnostics, ensure_ascii=True), flush=True)
    receipt["blocked_dependencies"] = blocked
    (RESULT / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    if not receipt["all_accepted"]:
        print("BLOCKED_BY_IMPORTS", json.dumps(blocked), flush=True)
        raise SystemExit(1)

if __name__ == "__main__":
    {"stage": stage, "check": compile_modules}[sys.argv[1]]()
