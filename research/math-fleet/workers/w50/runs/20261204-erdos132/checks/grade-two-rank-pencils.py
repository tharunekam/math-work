"""Compile the two-rank obstruction and high-radius counting modules with pinned sources."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

WORKSPACE = Path(os.environ["GITHUB_WORKSPACE"])
PACKET = Path("research/math-fleet/workers/w50/runs/20261204-erdos132")
ROOT_SHA = "3d511299864e5cdb9d16ac6c45dfd546b9129b57"
FORMAL_SHA = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_SHA = "0df444a360eaa60ab8c11dca51a86af692955474"
UPSTREAM_SHA = "eaa7d9e2bb27066f8f2a5a5493a2b67039912812"
PROVIDER_SHA = "3569afcd39078aef29c4203a16cdda369af4012c"
PROVIDER = WORKSPACE / "rank-provider" / PACKET
ROOTS = WORKSPACE / "roots" / PACKET
EVIDENCE = WORKSPACE / "evidence" / PACKET
UPSTREAM = WORKSPACE / "upstream"
OUT = WORKSPACE / "two-rank-result"
BUILD = Path(os.environ["RUNNER_TEMP"]) / "two-rank-build"
FORMAL = Path.cwd()
for directory in [OUT, BUILD]:
    directory.mkdir(parents=True, exist_ok=True)

def git_sha(directory):
    return subprocess.check_output(["git", "-C", str(directory), "rev-parse", "HEAD"], text=True).strip()

assert git_sha(WORKSPACE / "roots") == ROOT_SHA
assert git_sha(WORKSPACE / "rank-provider") == PROVIDER_SHA
assert git_sha(UPSTREAM) == UPSTREAM_SHA
assert git_sha(FORMAL) == FORMAL_SHA
assert git_sha(FORMAL / ".lake/packages/mathlib") == MATHLIB_SHA
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert "4.33.1" in version
env = dict(os.environ)
old_paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
env["LEAN_PATH"] = os.pathsep.join([str(BUILD), *old_paths])
owned = EVIDENCE / "certificates/pinned-pencils/research"
files = {p.stem:p for p in owned.glob("*.lean")}
groups = ["pencils", "pencil-rank", "pencil-followup", "finite"]
standard = {"Mathlib", "Mathlib.", "Lean", "Lean.", "Init", "Init.", "Batteries", "Batteries.", "Std", "Std."}

def upstream_name(name):
    leaf = name.split(".")[1]
    if name.startswith("OMAStatements.S_"):
        return UPSTREAM / "statements" / (leaf[2:].replace("_", "-") + ".lean")
    if name.startswith("OMAReductions.R_"):
        tags = leaf[2:].split("_")
        return UPSTREAM / "reductions" / ("-".join(tags[:2]) + "." + ".".join(tags[2:]) + ".lean")
    raise RuntimeError("Unknown canonical prefix " + name)

def source(name):
    if name.startswith(("OMAStatements.", "OMAReductions.")):
        return upstream_name(name)
    if name in files:
        return files[name]
    if name == "PencilRankBudget":
        return PROVIDER / "pencil-rank/PencilRankBudget.lean"
    if name == "PencilPinnedObstruction":
        return PROVIDER / "pencil-followup/PencilPinnedObstruction.lean"
    hits = [ROOTS / group / (name + ".lean") for group in groups]
    valid = [p for p in hits if p.is_file()]
    if len(valid) != 1:
        raise RuntimeError(f"{name}: {len(valid)} matches among {hits}")
    return valid[0]

def dependencies(content):
    result = []
    for line in content.splitlines():
        match = re.match(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_. \t]+)", line)
        if match:
            for module in match[1].split():
                if module.split(".")[0] not in standard and module not in result:
                    result.append(module)
    return result

receipt = {"evidence": git_sha(WORKSPACE / "evidence"), "root": ROOT_SHA, "rank_provider": PROVIDER_SHA, "upstream": UPSTREAM_SHA,
           "formal": FORMAL_SHA, "mathlib": MATHLIB_SHA, "lean": version, "modules": {}}
expected = {"CentralStars":9, "FrequentCentralStars":3, "TwoPinnedRanks":4, "TwoRankCover":3,
            "TwoRankLong":2, "HighDiameterSpokes":9}
results = {}

def check(name):
    if name in results:
        return results[name]
    src = source(name)
    raw = src.read_bytes()
    body = raw.decode()
    requirements = dependencies(body)
    statuses = [check(dependency) for dependency in requirements]
    record = {"path":str(src.relative_to(WORKSPACE)), "sha256":hashlib.sha256(raw).hexdigest(),
              "dependencies":requirements}
    receipt["modules"][name] = record
    if not all(statuses):
        record["blocked_by"] = [module for module,status in zip(requirements,statuses) if not status]
        results[name] = False
    else:
        relative = Path(*name.split("."))
        path = BUILD / relative.with_suffix(".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, path)
        command = ["lean", "-j1", "-o", str(relative.with_suffix(".olean")), str(relative.with_suffix(".lean"))]
        process = subprocess.run(command, cwd=BUILD, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        stdout = process.stdout.decode(errors="replace")
        print(f"--- {name} ---\n{stdout}\nexit={process.returncode}", flush=True)
        (OUT / (name+".log")).write_text(stdout)
        audits = {n:[x.strip() for x in used.split(",") if x.strip()] for n,used in
                  re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", stdout, re.M)}
        audits.update((n,[]) for n in re.findall(r"^'([^']+)' does not depend on any axioms", stdout, re.M))
        wanted = re.findall(r"^#print axioms ([\w.]+)", body, re.M)
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        clean = all(set(xs) <= allowed for xs in audits.values())
        good = process.returncode == 0 and clean and "sorryAx" not in stdout and "uses 'sorry'" not in stdout
        if name in expected:
            good = good and len(wanted) == expected[name] and set(wanted) == set(audits)
            good = good and re.search(r"(?m)^\s*(axiom|sorry|admit)\b", body) is None
        record.update(command=command, exit=process.returncode, axioms=audits, passed=good)
        results[name] = good
    (OUT/"receipt.json").write_text(json.dumps(receipt, indent=2)+"\n")
    return results[name]

top = []
for module in ["TwoRankLong", "HighDiameterSpokes"]:
    try:
        top.append(check(module))
    except (OSError, RuntimeError, ValueError) as error:
        receipt.setdefault("dependency_errors", {})[module] = str(error)
        print(f"{module}: {error}", flush=True)
        (OUT/"receipt.json").write_text(json.dumps(receipt, indent=2)+"\n")
        top.append(False)
if not all(top):
    raise SystemExit(1)
