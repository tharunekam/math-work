"""Compile the fixed two-bit dense Sidon construction and verify each original axiom audit."""
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys

source = Path(sys.argv[1]).resolve()
formal = Path(sys.argv[2]).resolve()
stage = Path(sys.argv[3]).resolve()
stage.mkdir(parents=True, exist_ok=True)
receipt = stage / "receipts"
receipt.mkdir(exist_ok=True)
lean = os.environ.get("LEAN_BIN", "lean")
lake = os.environ.get("LAKE_BIN", "lake")
commit = os.environ["GITHUB_SHA"]
assert subprocess.check_output(["git", "-C", source, "rev-parse", "HEAD"], text=True).strip() == commit
version = subprocess.check_output([lean, "--version"], text=True)
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version, version
(receipt / "commit.txt").write_text(commit + "\n")
(receipt / "version.txt").write_text(version)
paths = subprocess.check_output([lake, "env", sys.executable, "-c", "import os; print(os.environ['LEAN_PATH'])"],
                                cwd=formal, text=True).strip().split(os.pathsep)
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(stage)] + [str((formal/p).resolve()) for p in paths if p]))
allow = {"propext", "Quot.sound", "Classical.choice"}
seen, order, deps = set(), [], {}


def visit(module):
    if module in seen:
        return
    seen.add(module)
    original = source / (module + ".lean")
    contents = original.read_text(encoding="utf-8")
    # A dotted Mathlib or core import is part of the installed pinned project.
    imports = re.findall(r"^(?:public )?import (?:all )?([A-Za-z0-9_]+)\s*$", contents, flags=re.M)
    deps[module] = [name for name in dict.fromkeys(imports) if (source / (name+".lean")).is_file()]
    for dependency in deps[module]:
        visit(dependency)
    order.append(module)


full_roots = ("E39TaggedPrefixGraft", "E39ConcreteProductDigits", "E39SingleProductTag", "E39TagBudgetBarrier", "E39AffineTagOptimality", "E39FoldedHeightTags", "E39TaggedPrimeOwners", "E39ConstantRationalPower", "E39ActiveScales", "E39OddPrimeWitness", "E39ParityRationalPower", "E39IndexTwelveDeficit", "E39PrunedPrimeOwners", "E39PhysicalPrimeOwners", "E39OneSidedDeletion", "E39HeightClassSelection", "E39IntervalSelection", "E39ResidueSelection", "E39UnusedPrimeModuli", "E39IndexTwelveTags", "E39ThreeHeightColors", "E39ThreeStrideTags")

expected = {"E39TaggedPrefixGraft": 2, "E39ConcreteProductDigits": 2, "E39OneDigitWindow": 5, "E39SingleProductTag": 4, "E39TaggedVolumeWindow": 7, "E39TagBudgetBarrier": 4, "E39AffineTagOptimality": 3, "E39FoldedHeightTags": 2, "E39TaggedPrimeOwners": 3, "E39ThreeStrideTags": 4, "E39ThreeHeightColors": 3, "E39IndexTwelveTags": 5, "E39UnusedPrimeModuli": 3, "E39ResidueSelection": 7, "E39IntervalSelection": 5, "E39HeightClassSelection": 2, "E39PhysicalPrimeOwners": 5, "E39OneSidedDeletion": 7, "E39PrimeReconstruction": 5, "E39PrunedPrimeOwners": 5, "E39IndexTwelveDeficit": 14, "E39ParityPenalty": 6, "E39ParityGeometry": 3, "E39ParityPrimeHeight": 4, "E39ParityDeletion": 5,
            "E39ParitySidonSet": 4, "E39ParityDensity": 2, "E39ParityRationalPower": 4, "E39OddPrimeWitness": 4, "E39ActiveScales": 4, "E39SparseCharges": 3, "E39PrimeWitnesses": 4, "E39ConstantPenalty": 6,
            "E39ConstantGeometry": 3, "E39ConstantPrimeHeight": 4, "E39ConstantDeletion": 5,
            "E39ConstantSidonSet": 4, "E39ConstantDensity": 2, "E39ConstantRationalPower": 4}
requested_roots = sys.argv[4:]
if requested_roots:
    for module in requested_roots:
        if module not in expected:
            raise ValueError(f"Unknown audited entry point: {module}")
        visit(module)
    expected = {module: count for module, count in expected.items() if module in order}
else:
    for module in full_roots:
        visit(module)
    assert set(expected).issubset(order)
result = {}
failed = set()
for module in order:
    name = module + ".lean"
    original = (source / name).read_bytes()
    (stage/name).write_bytes(original)
    record = {"sha256": hashlib.sha256(original).hexdigest()}
    result[module] = record
    blocked = sorted(set(deps[module]) & failed)
    if blocked:
        record["blocked_imports"] = blocked
        failed.add(module)
        print(module, "depends on", blocked, flush=True)
        continue
    arguments = [lean, "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json", "-o", module+".olean", name]
    child = subprocess.run(arguments, cwd=stage, env=env, capture_output=True)
    (receipt/(module+".command")).write_text(shlex.join(arguments)+"\n")
    (receipt/(module+".stdout")).write_bytes(child.stdout)
    (receipt/(module+".stderr")).write_bytes(child.stderr)
    (receipt/(module+".exit")).write_text(str(child.returncode)+"\n")
    record["exit"] = child.returncode
    print(module, child.returncode, flush=True)
    sys.stdout.buffer.write(child.stdout + child.stderr)
    sys.stdout.buffer.flush()
    if child.returncode or b"sorryAx" in child.stdout + child.stderr:
        failed.add(module)
        continue
    stdout = [json.loads(line).get("data","") for line in child.stdout.splitlines() if line.strip()]
    decls = re.findall(r"^#print axioms ([.A-Za-z0-9_]+)", original.decode(), flags=re.M)
    if module in expected and len(decls) != expected[module]:
        failed.add(module)
    audited = []
    for decl in decls:
        reports = [msg for msg in stdout if re.search(r"'(?:[.\w]+\.)?" + re.escape(decl) + r"' (?:depends on axioms|does not depend on any axioms)", msg)]
        if len(reports) != 1:
            failed.add(module)
            record.setdefault("missing_audits", []).append(decl)
            continue
        value = reports[0]
        audited.append(value)
        match = re.search(r"depends on axioms: \[(.*?)\]", value)
        if "does not depend on any axioms" not in value and not (match and set(match[1].split(", ")) <= allow):
            failed.add(module)
    record["audits"] = audited
    record["olean_sha256"] = hashlib.sha256((stage/(module+".olean")).read_bytes()).hexdigest()
    (receipt/"progress.json").write_text(json.dumps(result, indent=2)+"\n")
(receipt/"complete.json").write_text(json.dumps({"commit":commit,"modules":result,"order":order,"failed":sorted(failed)},indent=2)+"\n")
if failed:
    raise SystemExit("Failed or blocked modules: " + ", ".join(sorted(failed)))
