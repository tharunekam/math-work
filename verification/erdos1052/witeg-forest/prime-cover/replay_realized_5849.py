"""Rebuild the balanced-state interpretation of the checked 5849 row.

Pass --proofs for the candidate lemmas directory and --row for the original
5849 replay directory containing the certified row oleans and Lookup.lean.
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

MODULES = (
    "WitegFraction", "WitegForest", "WitegFractionProof", "WitegBalance",
    "WitegBalanceLower", "WitegFiniteAbundance", "WitegDonorFilter",
    "WitegSlabJump", "WitegChoiceCoverage", "WitegChildState",
    "WitegBalancedChild", "WitegSlabPartition", "WitegCoveredSlab",
    "WitegBalanceJump", "WitegGenuineDispatch", "WitegRealizedStep5849", "WitegRealized5849",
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
    for name in MODULES:
        dest = work / (name + ".lean")
        item = {"module": name}
        if name in REUSED:
            # FinalForest is the module that defines the original row's
            # fraction and forest state. These wrappers introduce no names.
            dest.write_text("module\nprelude\npublic import FinalForest\n")
        else:
            source = proofs / dest.name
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
        result = subprocess.run(command, cwd=work, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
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
    (work / "realized-5849-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
