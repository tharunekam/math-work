"""Verify the frozen compiler evidence and replay its Lean source closure."""
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

PACKET = Path(__file__).resolve().parent
HERE = Path.cwd()
FORMAL = HERE / "formal"
STAGE = HERE / "stage"
RESULT = HERE / "results"
REPO = next(p for p in PACKET.parents if (p / ".git").exists())
LOCAL = set(["RamseyWeightedArithmetic","RamseyWeightedIncidence","RamseyWeightedGrid","RamseyWeightedOrder","RamseyWeightedFortyOne","RamseyWeightedExponent","RamseyWeightedNoise","RamseyWeightedDefects","RamseyDefectTuran","RamseyWeightedEdgeCost"])
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def stage():
    STAGE.mkdir(exist_ok=True)
    RESULT.mkdir(exist_ok=True)
    evidence = PACKET / "evidence"
    source_bytes = (evidence / "sources.json").read_bytes()
    frozen = json.loads(source_bytes)
    report = json.loads((evidence / "receipt.json").read_bytes())
    locations = json.loads((PACKET / "source-paths.json").read_bytes())
    modules = frozen["modules"]
    assert len(modules) == 38 and report["all_accepted"] and not report["blocked_dependencies"]
    assert set(modules) == set(report["modules"]) == set(locations)
    assert report["workflow"] == "e7cc9e8bf4456f91f541c40939fd74040ff938d3"
    assert sum(len(m["audits"]) for m in modules.values()) == 133
    for name, row in modules.items():
        data = (REPO / locations[name]).read_bytes()
        assert sha256(data).hexdigest() == row["sha256"], name
        assert sha1(f"blob {len(data)}\0".encode() + data).hexdigest() == row["blob"], name
        record = report["modules"][name]
        assert record["accepted"] and record["exit"] == 0 and not record["diagnostics"], name
        assert record["source_sha256"] == row["sha256"] and record["olean_sha256"], name
        assert set(record["audits"]) == set(row["audits"]), name
        assert all(set(xs) <= STANDARD_AXIOMS for xs in record["audits"].values()), name
        log = (evidence / "logs" / (name + ".log")).read_bytes()
        assert sha256(log).hexdigest() == record["stdout_sha256"], name
        (STAGE / (name + ".lean")).write_bytes(data)
    (RESULT / "sources.json").write_bytes(source_bytes)
    print("Verified 38 exact Lean sources, 38 compiler logs and 133 archived axiom audits.")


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
