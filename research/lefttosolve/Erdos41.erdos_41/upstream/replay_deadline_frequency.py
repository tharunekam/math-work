"""Check the finite-deadline and frequency bridges against the pinned FC signature."""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from functools import cache
from pathlib import Path

work, registry, stage, output = (Path(x).resolve() for x in sys.argv[1:5])
compiler = sys.argv[5]
source = work / "research/lefttosolve/Erdos41.erdos_41"
stage.mkdir(parents=True, exist_ok=True)
output.parent.mkdir(parents=True, exist_ok=True)
modules = {}
for f in sorted(source.rglob("*.lean"), key=lambda p: (len(p.parts), str(p))):
    modules.setdefault(f.stem, f)
r2 = "OMAReductions.R_Erdos41_erdos_41_R2"
modules[r2] = registry / "reductions/Erdos41.erdos_41.R2.lean"
targets = {
    "CubicPriceFrequencyUpstream": (
        "Erdos41.CubicPriceFrequency.root_iff_no_cubic_bound",
        "Erdos41.CubicPriceFrequency.root_iff_upper_full",
        "Erdos41.CubicPriceFrequency.root_iff_diagonal_escape"),
    "CrossPairLiminfUpstream": (
        "Erdos41.CrossPairProgressions.counting_liminf_eq_zero_of_superquadratic",),
    "UnitDeadlineUpstream": (
        "Erdos41.PrefixSearch.no_unit_prefix",
        "Erdos41.PrefixSearch.unit_deadline_false"),
    "UnitDeadline88Upstream": (
        "Erdos41.PrefixSearch.false_of_window",
        "Erdos41.PrefixSearch.no_unit_prefix_88",
        "Erdos41.PrefixSearch.unit_deadline_false_88"),
}
manifest = source / "upstream/physical-count-targets.json"
additional = json.loads(manifest.read_text())
for name, declarations in additional.items():
    if name in targets and tuple(declarations) != targets[name]:
        raise ValueError("inconsistent declaration set for " + name)
    targets[name] = tuple(declarations)
imports = re.compile(r"^[ \t]*(?:(?:public|private|meta)\s+)*import[ \t]+([^\s/]+)", re.M)
external = {"Init", "Lean", "Std", "Mathlib", "FormalConjectures", "Batteries"}
edges, ordered = {}, []
def visit(name):
    if name in edges:
        return
    deps = [dep for dep in imports.findall(modules[name].read_text())
            if dep.split(".")[0] not in external]
    edges[name] = deps
    for dep in deps:
        visit(dep)
    ordered.append(name)
for name in targets:
    visit(name)

@cache
def closure(root):
    result = {root}
    for dep in edges[root]:
        result.update(closure(dep))
    return result

changed = set()
event_file = os.environ.get("GITHUB_EVENT_PATH")
if event_file:
    event = json.loads(Path(event_file).read_text())
    for old in (event.get("before"), "HEAD^"):
        if not old:
            continue
        diff = subprocess.run(["git", "-C", str(work), "diff", "--name-only", old, "HEAD"],
                              capture_output=True, text=True)
        if diff.returncode == 0:
            changed.update(diff.stdout.splitlines())
            break
    for revision in event.get("commits", []):
        changed.update(revision.get("modified", ()))
        changed.update(revision.get("added", ()))
# A concurrency group may replace its pending run. Keep the entire added
# counting suite in each successor until it has produced an actual receipt.
selected = set(additional) if changed else set(targets)
for root in targets:
    if any(str(modules[dep].relative_to(work)) in changed for dep in closure(root) if dep != r2):
        selected.add(root)
needed = set().union(*(closure(root) for root in selected))
ordered = [name for name in ordered if name in needed]
print("Checking roots:", ", ".join(sorted(selected)), flush=True)

def commit(folder):
    return subprocess.check_output(["git", "-C", str(folder), "rev-parse", "HEAD"], text=True).strip()
version = subprocess.check_output([compiler, "--version"], text=True).strip()
if "4.33.1" not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
    raise RuntimeError(version)
env = dict(os.environ, LEAN_PATH=str(stage) + os.pathsep + os.environ["LEAN_PATH"])
report = {"source": commit(work), "reduction": commit(registry),
          "formalConjectures": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
          "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
          "lean": version, "targets": {k: targets[k] for k in sorted(selected)}, "modules": {}}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in ordered:
    src = modules[name]
    lean = Path(*name.split(".")).with_suffix(".lean")
    obj = lean.with_suffix(".olean")
    (stage / lean.parent).mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, stage / lean)
    command = [compiler, "-j1", "-DwarningAsError=true", "-Dexponentiation.threshold=262144",
               "-o", str(obj), str(lean)]
    entry = {"sourcePath": str(src.relative_to(registry if name == r2 else work)),
             "sha256": hashlib.sha256(src.read_bytes()).hexdigest(),
             "command": command}
    report["modules"][name] = entry
    blocked = [d for d in edges[name] if not report["modules"][d]["pass"]]
    if blocked:
        entry.update({"pass": False, "dependencyFailures": blocked})
    else:
        (stage / obj).unlink(missing_ok=True)
        proc = subprocess.run(command, cwd=stage, env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        stdout = proc.stdout
        size = (stage / obj).stat().st_size if (stage / obj).exists() else 0
        audit = {}
        for decl in targets.get(name, ()):
            match = re.search(re.escape("'" + decl + "'") +
                              r"\s+depends on axioms:\s*\[([^\]]*)\]", stdout)
            clean = "'" + decl + "' does not depend on any axioms" in stdout
            axioms = [x.strip() for x in match[1].split(",") if x.strip()] if match else []
            audit[decl] = {"printed": bool(match or clean), "axioms": axioms}
        passed = (proc.returncode == 0 and size > 0 and "sorryAx" not in stdout
                  and all(a["printed"] and set(a["axioms"]) <= allowed for a in audit.values()))
        entry.update({"pass": passed, "exit": proc.returncode, "bytes": size,
                      "stdout": stdout, "axiomAudit": audit,
                      "warnings": re.findall(r"(?m)^.*?warning:.*$", stdout)})
        if passed and name in targets:
            check = stage / ("Signature" + name + ".lean")
            check.write_text("import " + name +
                             "\n\n/-! Exact statement audit for the imported theorem objects. -/\n" +
                             "\n".join("#check @" + decl for decl in targets[name]) + "\n")
            signature = subprocess.run([compiler, "-j1", "-DwarningAsError=true", check.name], cwd=stage, env=env,
                                       text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            entry["signatureCommand"] = [compiler, "-j1", "-DwarningAsError=true", check.name]
            entry["signatureExit"] = signature.returncode
            entry["elaboratedTypes"] = signature.stdout
            passed = signature.returncode == 0 and all(
                decl in signature.stdout for decl in targets[name])
            entry["pass"] = passed
            print(signature.stdout, end="", flush=True)
        print(name, "PASS" if passed else "FAIL", flush=True)
        print(stdout, end="", flush=True)
    output.write_text(json.dumps(report, indent=2) + "\n")
sys.exit(0 if all(report["modules"][name]["pass"] for name in selected) else 1)
