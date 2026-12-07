"""Check independent native modules, preserving each command and any direct failures."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
workspace = Path(os.environ["GITHUB_WORKSPACE"])
run = Path("research/math-fleet/workers/w50/runs/20261204-erdos132/")
stage = Path.cwd()
task = sys.argv[1]
groups = {"gram0":[["fleet","finite",["ThirteenCutCore","PlanarGram","MixedGram"]],["evidence","finite",["RhombusPolarization"]],["evidence","certificates/nine-rhombus",["NineRhombus"]],["evidence","certificates/nine-pencils",["NineGramPencil"]],["evidence","certificates/nine-saturation",["NineIntegralGram001","NineIntegralGram036","NineIntegralGram065","NineIntegralGram112","NineIntegralGram141","NineIntegralGram153","NineIntegralGram163","NineIntegralGram176","NineIntegralGram197","NineIntegralGram222","NineIntegralGram248","NineIntegralGram265","NineIntegralGram287","NineIntegralGram322","NineIntegralGram336","NineIntegralGram355","NineIntegralGram379","NineIntegralGram397","NineIntegralGram424","NineIntegralGram446","NineIntegralGram459","NineIntegralGram498","NineIntegralGram525","NineIntegralGram567","NineIntegralGram585","NineIntegralGram599","NineIntegralGram611","NineIntegralGram632"]]],"gram1":[["fleet","finite",["ThirteenCutCore","PlanarGram","MixedGram"]],["evidence","finite",["RhombusPolarization"]],["evidence","certificates/nine-rhombus",["NineRhombus"]],["evidence","certificates/nine-pencils",["NineGramPencil"]],["evidence","certificates/nine-saturation",["NineIntegralGram019","NineIntegralGram050","NineIntegralGram082","NineIntegralGram116","NineIntegralGram142","NineIntegralGram156","NineIntegralGram165","NineIntegralGram177","NineIntegralGram198","NineIntegralGram227","NineIntegralGram261","NineIntegralGram266","NineIntegralGram289","NineIntegralGram327","NineIntegralGram340","NineIntegralGram371","NineIntegralGram387","NineIntegralGram406","NineIntegralGram435","NineIntegralGram455","NineIntegralGram489","NineIntegralGram504","NineIntegralGram554","NineIntegralGram569","NineIntegralGram592","NineIntegralGram608","NineIntegralGram616"]]],"gram2":[["fleet","finite",["ThirteenCutCore","PlanarGram","MixedGram"]],["evidence","finite",["RhombusPolarization"]],["evidence","certificates/nine-rhombus",["NineRhombus"]],["evidence","certificates/nine-pencils",["NineGramPencil"]],["evidence","certificates/nine-saturation",["NineIntegralGram035","NineIntegralGram056","NineIntegralGram095","NineIntegralGram118","NineIntegralGram151","NineIntegralGram160","NineIntegralGram169","NineIntegralGram182","NineIntegralGram211","NineIntegralGram234","NineIntegralGram262","NineIntegralGram281","NineIntegralGram293","NineIntegralGram335","NineIntegralGram354","NineIntegralGram376","NineIntegralGram388","NineIntegralGram416","NineIntegralGram437","NineIntegralGram458","NineIntegralGram496","NineIntegralGram521","NineIntegralGram563","NineIntegralGram576","NineIntegralGram596","NineIntegralGram609","NineIntegralGram631"]]]}
sources = {}
for checkout, folder, names in groups[task]:
    for name in names:
        if checkout == "upstream":
            path = workspace / checkout / folder / "erdos-132.lean"
        else:
            path = workspace / checkout / run / folder / (name + ".lean")
        sources[name] = path

dependencies = {
    name: re.findall(r"^\s*(?:(?:public|meta)\s+)*import\s+([\w.]+)", path.read_text(encoding="utf-8"), re.M)
    for name, path in sources.items()
}
if sys.argv[2] == "cache":
    imports = sorted({item for entries in dependencies.values() for item in entries
                      if item == "Mathlib" or item.startswith("Mathlib.")})
    # The official problem source imports all Mathlib, so the physical gate
    # fetches its entire pinned library without modifying that declaration.
    modules = [] if "Mathlib" in imports else imports
    subprocess.run(["lake", "exe", "cache", "get", *modules], check=True)
    actual = subprocess.check_output(["git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD"], text=True).strip()
    if actual != "0df444a360eaa60ab8c11dca51a86af692955474":
        raise ValueError("Unexpected Mathlib checkout " + actual)
    sys.exit(0)

ordered = []
def visit(name):
    if name not in ordered:
        for required in dependencies[name]:
            if required in sources:
                visit(required)
        ordered.append(name)
for name in groups[task][-1][2]:
    visit(name)
env = os.environ.copy()
env["LEAN_PATH"] = str(stage) + os.pathsep + env.get("LEAN_PATH", "")
results = workspace / "results"
results.mkdir(exist_ok=True)
report = {
    "group": task,
    "lean": subprocess.check_output(["lean", "--version"], text=True).strip(),
    "inputs": {checkout:subprocess.check_output(["git", "-C", str(workspace / checkout), "rev-parse", "HEAD"], text=True).strip()
               for checkout in ("evidence", "fleet", "formal", "upstream")},
    "modules": {}
}
failed = set()
for name in ordered:
    missing = failed.intersection(dependencies[name])
    if missing:
        failed.add(name)
        report["modules"][name] = {"status":"BLOCKED", "failed_imports":sorted(missing)}
        print("Blocked " + name + " on " + ", ".join(sorted(missing)), flush=True)
        continue
    source = sources[name]
    local = Path(*name.split(".")).with_suffix(".lean")
    local.parent.mkdir(exist_ok=True, parents=True)
    shutil.copyfile(source, local)
    command = ["lean", "-j1", "-o", str(local.with_suffix(".olean")), str(local)]
    sha = hashlib.sha256(local.read_bytes()).hexdigest()
    print("::group::" + name, flush=True)
    print("+ " + " ".join(command), flush=True)
    print(sha + "  " + str(local), flush=True)
    process = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env)
    output = process.stdout.decode("utf-8", errors="replace").replace("\r\n", "\n")
    print(output, end="" if output.endswith("\n") else "\n", flush=True)
    path = results / (name + ".log")
    path.write_bytes(output.encode("utf-8"))
    allowed = {"propext","Quot.sound","Classical.choice"}
    declarations = {marked:[word.strip() for word in axioms.split(",") if word.strip()]
                    for marked,axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",output)}
    declarations.update({marked:[] for marked in re.findall(r"'([^']+)' does not depend on any axioms",output)})
    hole = "sorryAx" in output or re.search(r"declaration uses [`']sorry[`']",output)
    accepted = not process.returncode and not hole and all(set(required)<=allowed for required in declarations.values())
    if name == "OMAStatements.S_erdos_132":
        accepted = process.returncode == 0
    else:
        extra = subprocess.run([sys.executable, str(workspace / "fleet" / run / "checks/audit_lean_log.py"),
                                str(local), str(path)], env=env)
        accepted = accepted and extra.returncode == 0
    report["modules"][name] = {"status":"PASS" if accepted else "FAIL","command":command,
                               "source_sha256":sha,"exit_code":process.returncode,"axioms":declarations}
    if not accepted:
        failed.add(name)
    (results / "receipt.json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")
    print("Lean exit " + str(process.returncode), flush=True)
    print("::endgroup::", flush=True)
print("Failed imports and direct errors: " + json.dumps(sorted(failed)), flush=True)
sys.exit(bool(failed))
