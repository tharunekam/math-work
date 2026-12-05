"""Recheck the dependency closure and reimport the exact regular Turán theorem."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

repo, output, math, build = (Path(x).resolve() for x in sys.argv[1:])
target = "Ramsey552.RegularTuran.ratio_tends_to_one"
math_sha = "e465da23299d8d4561ea6d0f4d56728c46ece88f"
standard = {"propext", "Classical.choice", "Quot.sound"}
report = {"target": target, "verdict": "incomplete", "closure": {}}
verdict = output / "regular-turan-verdict.json"
verdict.write_text(json.dumps(report, indent=2) + "\n")
def gitsha(path):
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
def digest(path):
    return sha256(path.read_bytes()).hexdigest()
def verify(name):
    if name in report["closure"]:
        return
    rec = rows[name]
    assert rec["module"] == name and rec["passed"] and rec["exit_code"] == 0, (name, rec)
    assert rec["unexpected_axioms"] == [], (name, rec)
    src = repo / rec["source"]
    log = output / (name + ".log")
    obj = build / (name + ".olean")
    assert src.stem == name and digest(src) == rec["sha256"], name
    imports = re.findall(r'^\s*(?:(?:public|meta|private)\s+)*import\s+([^\n]+)', src.read_text(), re.M)
    local = set()
    external = set()
    for group in imports:
        for dep in group.split():
            if dep.startswith("--"):
                break
            if dep in rows:
                local.add(dep)
            else:
                assert dep.split(".")[0] in {"Init","Lean","Std","Mathlib","Batteries","Aesop","Qq"}, dep
                external.add(dep)
    report["closure"][name] = {"source": rec["source"], "source_sha256": digest(src),
                              "log_sha256": digest(log), "object_sha256": digest(obj),
                              "imports": sorted(local), "external_imports": sorted(external)}
    for dep in sorted(local):
        verify(dep)

try:
    rows = {r["module"]: r for r in json.loads((output / "modules.json").read_text())}
    report["source_commit"] = gitsha(repo)
    report["mathlib_commit"] = gitsha(math)
    report["toolchain"] = (math / "lean-toolchain").read_text().strip()
    assert report["mathlib_commit"] == math_sha
    assert report["toolchain"] == "leanprover/lean4:v4.37.0-rc2"
    assert (output / "source-commit.txt").read_text().strip() == report["source_commit"]
    verify("RegularTuran")
    assert {"RegularTuran","TuranLimit","NativeExtrema","RelativePrimes","PrimeDensity"} <= set(report["closure"])
    probe = output / "RegularTuranReimport.lean"
    probe.write_text("import RegularTuran\n#print axioms " + target + "\n#print " + target + "\n")
    result = subprocess.run(["lean","-j1",str(probe)],cwd=math, capture_output=True, text=True)
    text = result.stdout + result.stderr
    log = output / "RegularTuranReimport.log"
    log.write_text(text)
    report["reimport"] = {"source_sha256": digest(probe), "log_sha256": digest(log), "exit": result.returncode}
    assert result.returncode == 0 and "sorryAx" not in text, text
    found = re.search("'" + re.escape(target) + r"' depends on axioms: \[([^\]]*)\]",text)
    assert found and set(found[1].split(", ")) == standard, text
    report["axioms"] = sorted(standard)
    report["verdict"] = "accepted"
except Exception as exc:
    report["verdict"] = "failed"
    report["error"] = repr(exc)
    raise
finally:
    verdict.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(target, report["verdict"], flush=True)
