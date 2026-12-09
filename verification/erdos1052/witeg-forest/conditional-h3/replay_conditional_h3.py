"""Replay the conditional implication from actual closed searches to registered H3.

The build directory must be separate from the source packet. The caller may
set LEAN_PATH to the pinned Mathlib and staged ancestral reduction outputs.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
REGISTERED = "WitegRegisteredH3Candidate"
PARENT = "Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^(?:(?:public|private|meta|all) )*import\s+([A-Za-z_][\w.]*)", re.M)
AXIOMS = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.S)
REQUIRED = {
    "OrdinaryProduct.from_registered",
    "WitegDispatchElimination.ordinary", "WitegDispatchElimination.sixHoles",
    "WitegSurvivorHeight.registered_survivor", "WitegRegisteredStart.initial_state",
    "WitegRegisteredBalance.from_registered", "WitegRegisteredLive.initial",
    "WitegRegisteredH3Candidate.registered_of_rejected_searches",
    "WitegRegisteredH3ConditionalAudit.exact_type",
}


def digest(data):
    return sha256(data).hexdigest()


def check_theorem(parent, candidate, meta):
    qualified = "OMA.R_" + PARENT.replace(".", "_") + ".H3"
    signature = parent.split("def H3 : Prop := ", 1)[1].split("\n\n", 1)[0]
    if digest(signature.encode()) != meta["upstream_H3_type_sha256"]:
        raise ValueError("registered target type mismatch")
    declared = candidate.split(
        "theorem registered_of_rejected_searches (closed : RejectedSearches) :", 1
    )[1].split(" := by", 1)[0].strip()
    if declared != qualified:
        raise ValueError("conditional conclusion differs from registered H3")
    return qualified


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work", type=Path, required=True)
    ap.add_argument("--official", type=Path, required=True)
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--validate-only", action="store_true")
    args = ap.parse_args()
    work = args.work.resolve()
    if work == HERE:
        raise ValueError("choose a separate build directory")
    work.mkdir(parents=True, exist_ok=True)
    meta = json.loads((HERE / "registered-h3-conditional-inputs.json").read_text())
    archive = HERE / "registered-h3-conditional-sources.tar.gz"
    if digest(archive.read_bytes()) != meta["archive_sha256"]:
        raise ValueError("source archive digest mismatch")
    parent = args.official.resolve() / "reductions" / (PARENT + ".lean")
    blob = subprocess.check_output(["git", "hash-object", str(parent)], text=True).strip()
    if blob != meta["parent_blob"]:
        raise ValueError("upstream parent source does not match")
    app = (HERE / (REGISTERED + ".lean")).read_bytes()
    qualified = check_theorem(parent.read_text(), app.decode(), meta)
    provenance = meta["provenance"]
    overlap = provenance["shared_source_digests"]
    if len(overlap) != 42 or provenance["generic_modules"] != 57:
        raise ValueError("incorrect source group counts")
    for name, values in overlap.items():
        if values["generic"] != values["original_registered"] or values["generic"] != meta["modules"][name]:
            raise ValueError("source overlap differs: " + name)
    names = list(meta["modules"])
    all_names = set(names)
    external = set(meta["external_imports"])
    done = set()
    with tarfile.open(archive, "r:gz") as tar:
        entries = tar.getmembers()
        if len(entries) != len(names):
            raise ValueError("incorrect source packet length")
        for module, entry in zip(names, entries):
            if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", module) or entry.name != module + ".lean" or not entry.isfile():
                raise ValueError("invalid module entry: " + entry.name)
            data = tar.extractfile(entry).read()
            if digest(data) != meta["modules"][module] or (module == REGISTERED and data != app):
                raise ValueError("module digest mismatch: " + module)
            for dependency in IMPORT.findall(data.decode()):
                if dependency in all_names:
                    if dependency not in done:
                        raise ValueError(f"{module} precedes its internal dependency {dependency}")
                elif dependency not in external:
                    raise ValueError(f"unrecorded external import {dependency}")
            (work / entry.name).write_bytes(data)
            done.add(module)
    print(f"Validated {len(names)} source modules, one source per name; 42 shared source digests and exact conditional H3 target.", flush=True)
    if args.validate_only:
        return
    lean = shutil.which(args.lean) or args.lean
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if meta["lean_commit"] not in version:
        raise ValueError("wrong official compiler: " + version)
    env = dict(os.environ)
    env["LEAN_PATH"] = str(work) + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
    env["LEAN_NUM_THREADS"] = "1"
    logs = work / "receipts"
    logs.mkdir(exist_ok=True)
    report = {"compiler": version, "baseline": meta["upstream_commit"], "scope": "RejectedSearches implies " + qualified,
              "source_archive_sha256": meta["archive_sha256"], "modules": [], "axioms": {}}
    receipt = logs / "registered-h3-conditional.json"
    for n, module in enumerate(names):
        command = [lean, "-j1", "-DElab.async=false", "-DwarningAsError=true", "-o", module + ".olean", module + ".lean"]
        print(f"[{n+1}/{len(names)}] {module}", flush=True)
        result = subprocess.run(command, cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        text = result.stdout
        (logs / (module + ".log")).write_text(text)
        item = {"name": module, "source_sha256": meta["modules"][module], "exit": result.returncode, "command": command}
        report["modules"].append(item)
        receipt.write_text(json.dumps(report, indent=2) + "\n")
        if result.returncode:
            raise RuntimeError(f"{module}: compiler exit {result.returncode}\n{text}")
        item["olean_sha256"] = digest((work / (module + ".olean")).read_bytes())
        for name, raw in AXIOMS.findall(text):
            used = {a.strip() for a in raw.split(",") if a.strip()}
            if not used <= ALLOWED:
                raise RuntimeError(f"unsupported axioms for {name}: {used - ALLOWED}")
            report["axioms"][name] = sorted(used)
    missing = REQUIRED - report["axioms"].keys()
    if missing:
        raise RuntimeError(f"expected axiom audits were not printed: {missing}")
    report["verified"] = True
    report["unconditional_H3_proved"] = False
    receipt.write_text(json.dumps(report, indent=2) + "\n")
    print("Kernel replay and axiom audit passed.", flush=True)


if __name__ == "__main__":
    main()
