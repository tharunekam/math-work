"""Compile the unchanged component lemmas and the physical level-18 conclusions."""

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time


def file_hash(path):
    return sha256(path.read_bytes()).hexdigest()


def main():
    workspace = Path(os.environ["GITHUB_WORKSPACE"])
    evidence = workspace / "evidence"
    formal = workspace / "formal"
    packet = Path("verification/erdos1052/level18-seed/stage2")
    worker = Path("research/math-fleet/workers/w154/valuation53")
    sources = [
        worker / "Repeated53Levels.lean",
        worker / "UnitaryOrdinaryPaths.lean",
        Path("lemmas/SeedSuccessorSieveRules53e6.lean"),
        Path("lemmas/Level18ProductLaws.lean"),
        Path("lemmas/SeedSieveData53e6.lean"),
        Path("lemmas/SeedSieveCert53e6.lean"),
        Path("lemmas/SeedSuccessorSieve53e6.lean"),
        packet / "SeedResidues.lean",
        packet / "SeedExponent.lean",
        packet / "SeedOrder.lean",
        packet / "ResidualCofactor.lean",
        Path("lemmas/SeedSieveGcd53E6.lean"),
        Path("lemmas/SeedSieveResidueCover53e6.lean"),
        Path("lemmas/SeedSuccessorSieveRange53e6.lean"),
        Path("lemmas/Level18Physical.lean"),
    ]
    receipts = workspace / "physical-receipts"
    receipts.mkdir()
    objects = formal / "PhysicalObjects"
    objects.mkdir()
    env = dict(os.environ, LEAN_PATH=str(objects) + os.pathsep + os.environ["LEAN_PATH"])
    state = {
        "accepted": False,
        "revisions": {p: subprocess.check_output(["git", "-C", workspace / p, "rev-parse", "HEAD"], text=True).strip()
                      for p in ("evidence", "formal", "canonical")},
        "sources": {},
        "commands": [],
    }

    state["revisions"]["mathlib"] = subprocess.check_output(
        ["git", "-C", formal / ".lake/packages/mathlib", "rev-parse", "HEAD"], text=True
    ).strip()
    state["registered_module"] = os.environ["MODULE"]

    def save():
        (receipts / "receipt.json").write_text(json.dumps(state, indent=2) + "\n")

    def run(name, command, *, required=True):
        stdout = receipts / (name + ".stdout")
        stderr = receipts / (name + ".stderr")
        start = time.monotonic()
        print(name, command, flush=True)
        with stdout.open("wb") as out, stderr.open("wb") as err:
            proc = subprocess.run(command, cwd=formal, env=env, stdout=out, stderr=err)
        state["commands"].append({
            "command": list(map(str, command)), "exit": proc.returncode,
            "seconds": round(time.monotonic() - start, 3),
            "stdout": stdout.name, "stderr": stderr.name,
        })
        save()
        if proc.returncode:
            print(stdout.read_text(errors="replace")[-4000:], flush=True)
            print(stderr.read_text(errors="replace")[-4000:], flush=True)
            if required:
                raise SystemExit(proc.returncode)
        return stdout.read_text()

    save()
    run("lean-version", ["lean", "--version"])
    for src in sources:
        source = evidence / src
        target = formal / src.name
        shutil.copyfile(source, target)
        state["sources"][str(src)] = {
            "sha256": file_hash(source),
            "git_blob": subprocess.check_output(["git", "-C", evidence, "rev-parse", f"HEAD:{src}"], text=True).strip(),
        }
        options = ["-j1"]
        if src.parent != worker:
            options.extend(["-s", "32768", "-DElab.async=false", "-DwarningAsError=true"])
        output = objects / (src.stem + ".olean")
        run(src.stem, ["lean", *options, "-o", str(output), src.name])
        state["sources"][str(src)]["olean_sha256"] = file_hash(output)

    expected = [
        "Level18Physical.laws", "Level18Physical.seed_residue", "Level18Physical.cofactor_passes",
        "Level18Physical.pure_cofactor_gt_5000", "Level18Physical.triple_cofactor_gt_5000",
    ]
    audit = receipts / "PhysicalAudit.lean"
    audit.write_text("import Level18Physical\n\n/-! Named axiom checks for the registered physical premises. -/\n\n"
                     + "".join(f"#print axioms {name}\n" for name in expected))
    shutil.copyfile(audit, formal / audit.name)
    raw = run("physical-axioms", [
        "lean", "-j1", "-s", "32768", "-DElab.async=false", "-DwarningAsError=true", audit.name,
    ], required=False)
    run("physical-kernel", ["leanchecker", "--fresh", "Level18Physical"], required=False)
    for verdict in state["commands"][-2:]:
        if verdict["exit"]:
            raise SystemExit(verdict["exit"])
    matched = {}
    for line in raw.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
        if not match:
            raise ValueError(f"Unexpected audit output: {line}")
        name, values = match.groups()
        axioms = values.split(", ") if values else []
        if name in matched or not set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"Failed named axiom audit: {line}")
        matched[name] = axioms
    if list(matched) != expected:
        raise ValueError(f"Named audit mismatch: {list(matched)}")
    state["axioms"] = matched
    state["accepted"] = True
    save()


if __name__ == "__main__":
    main()
