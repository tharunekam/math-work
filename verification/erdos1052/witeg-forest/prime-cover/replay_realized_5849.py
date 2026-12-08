"""Rebuild the balanced-state interpretation of the checked 5849 row.

Pass --proofs for the candidate lemmas directory and --row for the original
5849 replay directory containing the certified row oleans and Lookup.lean.
Pass --prime-cover for the directory containing the genuine-prime floor proof
sources to additionally check the semantic upper bound and final row theorem.
The --work directory contains all generated proof adapters and compiler logs.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

MODULES = (
    "WitegFraction", "WitegForest", "WitegFractionProof", "WitegBalance",
    "WitegBalanceLower", "WitegFiniteAbundance", "WitegDonorFilter",
    "WitegSlabJump", "WitegChoiceCoverage", "WitegChildState",
    "WitegBalancedChild", "WitegSlabPartition", "WitegCoveredSlab",
    "WitegBalanceJump", "WitegGenuineDispatch", "WitegRealizedStep5849", "WitegRealized5849",
)
UPPER_MODULES = (
    "TagCancellation", "WitegSixSlabFloor", "WitegRefinedTagMass", "WitegResidualDonors",
    "WitegLeastDonor", "WitegAllocatedMass", "WitegFractionRat", "WitegCapacityIndex",
    "GenuineFloor", "GenuineFloorOrder", "WitegRecordedMass", "WitegRecordedBlock",
    "WitegPending5849", "WitegUpper5849",
)
SHARED = {"WitegFiniteAbundance", "WitegDonorFilter", "WitegSlabJump"}
REUSED = {"WitegFraction", "WitegForest"}
DECLARATION = re.compile(r"^(?:private )?(?:theorem|def|abbrev) |^(?:namespace |end\b)")
EXECUTABLE = re.compile(r"^(?:private )?(?:def|abbrev) ([A-Za-z_0-9]+)")
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def proof_adapter(name, source, lookup):
    # Lookup owns the executable declarations. Check the original proofs
    # against those declarations instead of importing duplicate constants.
    body = source[source.index("namespace " + name):]
    lines = []
    removed = []
    skip = False
    for line in body.splitlines(keepends=True):
        if DECLARATION.match(line):
            entry = EXECUTABLE.match(line)
            skip = entry is not None
            if entry:
                decl = entry.group(1)
                if not re.search(r"^def " + re.escape(decl) + r"\b", lookup, re.M):
                    raise ValueError(f"missing executable declaration {name}.{decl} in Lookup")
                removed.append(decl)
        if not skip:
            lines.append(line)
    if not removed:
        raise ValueError(f"no executable declarations found in {name}")
    imports = "prelude\nimport Init\nimport Lookup\n"
    if name == "WitegSlabJump":
        imports += "import WitegFiniteAbundance\n"
    return imports + "\n" + "".join(lines), removed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proofs", type=Path, required=True)
    parser.add_argument("--row", type=Path, required=True)
    parser.add_argument("--prime-cover", type=Path)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    proofs = args.proofs.resolve()
    row = args.row.resolve()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    version = subprocess.check_output([args.lean, "--version"], text=True)
    if PIN not in version:
        raise RuntimeError(f"expected official Lean 4.33.1, received {version}")
    lookup = (row / "Lookup.lean").read_text()
    row_names = ["Lookup", "FinalForest", "PrimePoolCover", "CoveredBranch",
                 "FlagSound", "RowClosure", "ClosurePart021", "WitegPruneRow5849"]
    modules = MODULES
    if args.prime_cover:
        modules += UPPER_MODULES
        row_names.extend(["PrimeFloorLookup", "WitegPruneArithmetic", "WitegPruneSound"])
    receipt = {
        "lean": version.strip(),
        "row_artifacts": {name: digest(row / (name + ".olean")) for name in row_names},
        "modules": [],
    }
    env = os.environ.copy()
    search = [str(work), str(row)]
    if env.get("LEAN_PATH"):
        search.append(env["LEAN_PATH"])
    env["LEAN_PATH"] = os.pathsep.join(search)
    for name in modules:
        dest = work / (name + ".lean")
        item = {"module": name}
        if name in REUSED:
            # FinalForest is the module that defines the original row's
            # fraction and forest state. These wrappers introduce no names.
            dest.write_text("module\nprelude\npublic import FinalForest\n")
        else:
            directory = args.prime_cover.resolve() if name in {"GenuineFloor", "GenuineFloorOrder"} else proofs
            source = directory / dest.name
            item["source_sha256"] = digest(source)
            if name in SHARED:
                body, removed = proof_adapter(name, source.read_text(), lookup)
                dest.write_text(body)
                item["existing_row_declarations"] = removed
            else:
                shutil.copyfile(source, dest)
        item["compiled_source_sha256"] = digest(dest)
        command = [args.lean, "-j1", "-DElab.async=false", "-DwarningAsError=true",
                   "-o", name + ".olean", name + ".lean"]
        attempts = []
        for attempt in range(4):
            result = subprocess.run(command, cwd=work, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            attempts.append(result.returncode)
            if result.returncode != -9:
                break
            if attempt < 3:
                time.sleep(2)
        item["return_codes"] = attempts
        (work / (name + ".log")).write_text(result.stdout)
        if result.returncode != 0:
            raise RuntimeError(f"{name} returned {result.returncode}\n{result.stdout}")
        item["olean_sha256"] = digest(work / (name + ".olean"))
        receipt["modules"].append(item)
    endpoint = (work / "WitegRealized5849.log").read_text()
    for declaration in ("lower", "branches", "excludes"):
        match = re.search(r"'WitegRealized5849\." + declaration +
                          r"' depends on axioms: \[(.*?)\]", endpoint, re.S)
        if not match or not set(match[1].split(", ")) <= ALLOWED:
            raise RuntimeError(f"failed axiom audit of {declaration}")
    receipt["audit"] = endpoint
    receipt["remaining_premise"] = "The semantic upper flag of the original 5849 row."
    filename = "realized-5849-receipt.json"
    if args.prime_cover:
        checks = {
            "WitegRecordedMass": ("recorded_prices", "pending_bound"),
            "WitegRecordedBlock": ("exact_balance", "block_value", "threshold"),
            "WitegPending5849": ("pending_at",),
            "WitegUpper5849": ("upper", "excludes"),
        }
        advanced = {}
        for name, declarations in checks.items():
            output = (work / (name + ".log")).read_text()
            namespace = "WitegUpper5849" if name == "WitegPending5849" else name
            for decl in declarations:
                label = namespace + "." + decl
                pattern = "'" + re.escape(label) + r"' depends on axioms: \[(.*?)\]"
                match = re.search(pattern, output, re.S)
                if not match or not set(match[1].split(", ")) <= ALLOWED:
                    raise RuntimeError(f"failed axiom audit of {label}")
                advanced[label] = match[1].split(", ")
        receipt["upper_declarations"] = advanced
        receipt["remaining_premise"] = (
            "For each realizable state at a recorded exponent, its terminal endpoint "
            "product times its true repeated multiplier is at most that level's price."
        )
        filename = "upper-5849-receipt.json"
    (work / filename).write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
