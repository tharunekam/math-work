"""Restore the stock physical bank and audit all 98 limitations and their 433 uses."""

from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

from generate_exceptional_stock_blocks import emit


workspace = Path(os.environ["GITHUB_WORKSPACE"])
run = Path("research/math-fleet/workers/w50/runs/20261204-erdos132")
original = workspace / "stock" / run
worker = workspace / "mainworker" / run
updated = workspace / "evidence" / run
report = workspace / "stock-physical-receipt"
report.mkdir(exist_ok=True)
build = Path(os.environ["RUNNER_TEMP"]) / "eleven-stock-transfer"
build.mkdir()
sys.path.insert(0, str(original / "certificates"))
from assemble_nine_ten import NAMES, digest, restore, slot


def restore_providers():
    release = json.loads((original / "certificates/nine-ten-checked-release.json").read_text())
    records = {slot(record["name"]): record for record in release["artifacts"]}
    assert len(release["artifacts"]) == len(NAMES) and records.keys() == set(NAMES)
    with TemporaryDirectory(dir=build) as scratch:
        folders = [restore(records[name], build / name, Path(scratch)) for name in NAMES]
    shared = {}
    for directory in folders:
        for source in directory.rglob("*.lean"):
            module = source.relative_to(directory).as_posix()
            actual = digest(source)
            assert shared.setdefault(module, actual) == actual, module
    manifest = json.loads((original / "certificates/indexed-six-source-hashes.json").read_text())
    assert manifest["patterns"] == 4835 and len(manifest["source_sha256"]) == 617
    assert all(shared.get(name) == sha for name, sha in manifest["source_sha256"].items())
    for name in ("AllActualExclusions", "AllSixRootObstructions"):
        assert any((folder / (name + ".olean")).is_file() for folder in folders), name
    (report / "providers.json").write_text(json.dumps(release, indent=2))
    return folders


providers = restore_providers()
generated = build / "generated"
block_modules = emit(updated, generated)
sources = {}
for source in sorted(worker.rglob("*.lean")):
    sources.setdefault(source.stem, source)
for directory in (updated / "finite", updated / "certificates/eleven-core/exceptional-lean",
                  updated / "certificates/eleven-core/stock-physical", generated):
    for source in sorted(directory.glob("*.lean")):
        if source.stem.startswith(("FieldExceptional", "Exceptional")):
            sources[source.stem] = source
sources["OMAStatements.S_erdos_132"] = workspace / "oma/statements/erdos-132.lean"
env = os.environ.copy()
mathlib = [str(Path(part).resolve()) for part in env["LEAN_PATH"].split(os.pathsep) if part]
env["LEAN_PATH"] = os.pathsep.join([str(build), *map(str, providers), *mathlib])
outcomes = {}
allow = {"Classical.choice", "propext", "Quot.sound"}
toolchain = subprocess.check_output(["lean", "--version"], text=True).strip()
assert "4.33.1" in toolchain


def validate(module):
    if module in outcomes:
        return outcomes[module]["passed"]
    subpath = Path(*module.split("."))
    if any((folder / subpath.with_suffix(".olean")).is_file() for folder in providers):
        return True
    source = sources[module]
    content = source.read_text()
    imports = re.findall(r"^(?:public )?(?:meta )?import ([\w.]+)", content, re.M)
    missing = [name for name in imports if name in sources and not validate(name)]
    local = build / subpath.with_suffix(".lean")
    local.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, local)
    command = ["lean", "-j1", "-o", str(subpath.with_suffix(".olean")), str(subpath.with_suffix(".lean"))]
    if missing:
        code = 125
        stdout = "Blocked by " + repr(missing)
    else:
        process = subprocess.run(command, cwd=build, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        code = process.returncode
        stdout = process.stdout.decode("utf-8", errors="replace")
    axioms = {name: [a.strip() for a in used.split(",") if a.strip()]
              for name, used in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", stdout, re.M)}
    axioms.update({name: [] for name in re.findall(r"^'([^']+)' does not depend on any axioms", stdout, re.M)})
    printed = re.findall(r"^#print axioms ([\w.]+)", content, re.M)
    passed = code == 0 and all(set(used) <= allow for used in axioms.values())
    if module != "OMAStatements.S_erdos_132":
        passed = passed and "sorryAx" not in stdout and "uses 'sorry'" not in stdout
    if module.startswith(("ExceptionalCatalogue", "ExceptionalStock", "ExceptionalTwoPins")):
        passed = passed and all(any(n == x or n.endswith("." + x) for n in axioms) for x in printed)
    print(module, code, len(axioms), flush=True)
    if not passed:
        print(stdout[-6500:], flush=True)
    (report / (module + ".log")).write_text(stdout)
    if source.parent == generated:
        shutil.copyfile(source, report / source.name)
    outcomes[module] = dict(passed=bool(passed), exit=code, sha256=digest(source), command=command, axioms=axioms)
    (report / "receipt.json").write_text(json.dumps(dict(
        lean=toolchain, source=os.environ["GITHUB_SHA"], modules=outcomes), indent=2))
    return bool(passed)


targets = ["ExceptionalCatalogueTransfer", "ExceptionalTwoPins",
           *["ExceptionalCataloguePage" + str(i) for i in range(8)], *block_modules]
verdicts = [validate(name) for name in targets]
audits = {name for record in outcomes.values() if record["passed"] for name in record["axioms"]}
physical = [name for name in audits if re.fullmatch(r"Erdos132\.FieldTables\.Exceptional\.Leaves\.denied\d+", name)]
leaves = [name for name in audits if re.fullmatch(r"Erdos132\.FieldTables\.Exceptional\.Leaves\.Stock\.rejects\d+", name)]
print("Physical obstructions:",len(physical),"Physical leaf contradictions:",len(leaves),flush=True)
sys.exit(0 if all(verdicts) and (len(physical),len(leaves)) == (98,433) else 1)
