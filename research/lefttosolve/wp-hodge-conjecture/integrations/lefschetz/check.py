"""Check the projective scheme comparison against pinned donor and registered sources."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


root = Path.cwd()
worker = (root.parent / "worker").resolve()
registered = root.parent / "registered"
research = worker / "research/lefttosolve/wp-hodge-conjecture"
integration = research / "integrations/lefschetz"
results = root.parent / "results"
results.mkdir(exist_ok=True)
lib = root / ".lake/build/lib/lean"
known = {}
commands = []
receipt = {
    "worker": os.environ["GITHUB_SHA"],
    "donor": os.environ["DONOR"],
    "mathlib": os.environ["MATHLIB"],
    "registered": os.environ["REGISTERED"],
    "run": os.environ["GITHUB_RUN_ID"],
    "lean": (results / "lean-version.txt").read_text().strip(),
    "modules": known,
    "commands": commands,
}


def save():
    temp = results / "scheme-receipt.tmp"
    temp.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n")
    temp.replace(results / "scheme-receipt.json")


def run(args, module):
    proc = subprocess.run(args, capture_output=True, text=True, encoding="utf-8")
    row = dict(module=module, args=args, exit_code=proc.returncode, stdout=proc.stdout, stderr=proc.stderr)
    commands.append(row)
    save()
    print("W863_SCHEME_COMMAND", json.dumps(row, ensure_ascii=True), flush=True)
    return proc.returncode == 0


def object_id(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def blob_at(repo, rev, path):
    return subprocess.check_output(["git", "-C", str(repo), "rev-parse",
                                    f"{rev}:{path}"], text=True).strip()


ordinary = json.loads((research / "modules.json").read_text())
extra = json.loads((integration / "modules.json").read_text())
integrated = {s.stem for s in integration.glob("W863*.lean")}
if set(extra) != integrated:
    raise ValueError("The integration manifest must cover every comparison module")

sources = {
    "OMAStatements.S_wp_hodge_conjecture": (
        registered / "statements/wp-hodge-conjecture.lean", [], "3a83d9fa72d8630839eee225f00391912cac7dac"),
    "OMAReductions.R_wp_hodge_conjecture_R1": (
        registered / "reductions/wp-hodge-conjecture.R1.lean", [], "cb32d038145b3bdac3941eebfd41887b6c2a8c2d"),
}
visiting = set()


def module_imports(source):
    return re.findall(r"^(?:public[ \t]+)?import[ \t]+([A-Za-z0-9_.]+)[ \t]*$", source, re.M)


def register(name):
    if name in sources:
        return
    if name in visiting:
        raise ValueError(f"Cyclic worker import at {name}")
    if name not in extra and name not in ordinary:
        raise ValueError(f"Unknown worker module {name}")
    visiting.add(name)
    path = (integration if name in extra else research) / f"{name}.lean"
    for dep in module_imports(path.read_text()):
        if dep.startswith("W863"):
            register(dep)
    source_oid = blob_at(worker, receipt["worker"], path.relative_to(worker))
    names = extra[name] if name in extra else ordinary[name]
    if not names or len(names) != len(set(names)):
        raise ValueError(f"Invalid public declarations for {name}")
    sources[name] = (path, names, source_oid)
    visiting.remove(name)


for module in extra:
    register(module)

toolchain_lib = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "lib" / "lean"


def supplied_by_toolchain(module):
    parts = module.split(".")
    return (parts[0] in {"Init", "Std", "Lean", "Lake"}
            and toolchain_lib.joinpath(*parts).with_suffix(".olean").is_file())


built = set()
for name, (source, decls, expected) in sources.items():
    raw = source.read_bytes()
    if object_id(raw) != expected:
        raise ValueError(f"Wrong source for {name}")
    imports = module_imports(raw.decode())
    local = [dep for dep in imports if dep in sources]
    if any(dep not in known for dep in local):
        raise ValueError(f"Input order must place every worker dependency before {name}")
    blocked = [dep for dep in local if not known[dep]["passed"]]
    row = {"source_blob": expected, "source_sha256": hashlib.sha256(raw).hexdigest(),
           "declarations": decls, "imports": imports, "blocked_by": blocked, "passed": False}
    known[name] = row
    save()
    if blocked:
        continue
    row["toolchain_imports"] = [dep for dep in imports if supplied_by_toolchain(dep)]
    external = [dep for dep in imports
                if dep not in sources and dep not in built and dep not in row["toolchain_imports"]]
    if external:
        if not run(["lake", "build", *external], name):
            continue
        built.update(external)
    relative = Path(*name.split("."))
    lean = relative.with_suffix(".lean")
    lean.parent.mkdir(exist_ok=True, parents=True)
    shutil.copyfile(source, lean)
    olean = lib / relative.with_suffix(".olean")
    olean.parent.mkdir(exist_ok=True, parents=True)
    args = ["lake", "env", "lean"]
    if name in extra:
        args.append("-DautoImplicit=false")
    if decls:
        args.append("-DwarningAsError=true")
    if not run([*args, "-o", str(olean.relative_to(root)), str(lean)], name):
        continue
    if decls:
        audit = root / "W863SchemeAudit.lean"
        names = ",\n    ".join("\x60\x60" + d for d in decls)
        audit.write_text(
            f"import {name}\nimport Lean\nopen Lean Elab Command\n"
            "run_cmd do\n"
            "  let allowed := #[\x60\x60propext, \x60\x60Classical.choice, \x60\x60Quot.sound]\n"
            f"  let declarations := #[{names}]\n"
            "  for decl in declarations do\n"
            "    let axioms ← Lean.collectAxioms decl\n"
            "    let unexpected := axioms.filter fun ax => !allowed.contains ax\n"
            "    unless unexpected.isEmpty do throwError m!\"Unexpected axioms for {decl}: {unexpected.toList}\"\n"
            "    logInfo m!\"{decl}: {axioms.toList}\"\n")
        if not run(["lake", "env", "lean", "-DwarningAsError=true", audit.name], name):
            continue
    row["passed"] = True
    save()
    print("W863_SCHEME_PASSED", name, expected, len(decls), flush=True)

sys.exit(0 if all(row["passed"] for row in known.values()) else 1)
