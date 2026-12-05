"""Replay and kernel-check four exact canonical Jacobsthal cutoff intervals."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import traceback

CUTOFFS = {79: 1177, 83: 1589, 89: 1541, 97: 567}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8", newline="\n")


def run_python(script, *args):
    subprocess.run([sys.executable, "-X", "utf8", "-I", str(script), *map(str, args)], check=True)


def generated_files(directory):
    result = {}
    for path in sorted(directory.iterdir()):
        if not path.is_file():
            raise ValueError("unexpected generated directory")
        data = path.read_bytes().replace(b"\r\n", b"\n")
        path.write_bytes(data)
        if path.suffix == ".lean" and re.search(
            rb"\b(?:sorry|admit|axiom|sorryAx|native_decide|implemented_by|unsafe)\b", data
        ):
            raise ValueError("disallowed generated Lean token")
        result[path.name] = sha256(data).hexdigest()
    return result


def check_cutoff(source, report, cutoff, leaf_count):
    target = report / ("cutoff-" + str(cutoff))
    target.mkdir(parents=True, exist_ok=True)
    certificate = source / ("certificate" + str(cutoff) + ".json")
    witness = source / ("witness" + str(cutoff) + ".json")
    bigint = subprocess.check_output([
        "node", str(source / "replay-pair.mjs"), str(certificate), str(witness)
    ])
    if bigint != (source / ("verified" + str(cutoff) + "-bigint.json")).read_bytes():
        raise ValueError("independent BigInt replay differs")
    (target / "bigint.json").write_bytes(bigint)
    integer = subprocess.check_output([
        sys.executable, "-X", "utf8", "-I", str(source / "replay-pair.py"),
        str(certificate), str(witness),
    ])
    (target / "finite-integers.json").write_bytes(integer)
    first, second = json.loads(bigint), json.loads(integer)
    first["primorial"] = int(first["primorial"])
    first["consecutive_units"] = list(map(int, first["consecutive_units"]))
    if {key: value for key, value in second.items() if key != "certificate_sha256"} != first:
        raise ValueError("Python and BigInt replays differ")
    if second["proof"]["leaves"] != leaf_count or second["proof"]["least_margin"] != 1:
        raise ValueError("finite certificate counts or exact margin differ")
    generated, repeated = target / "sources", target / "repeat"
    run_python(source / "export.py", certificate, target / "finite-integers.json", generated)
    run_python(source / "export.py", certificate, target / "finite-integers.json", repeated)
    hashes = generated_files(generated)
    if hashes != generated_files(repeated):
        raise ValueError("exact Lean generator is not reproducible")
    save(target / "generated-sha256.json", hashes)
    shutil.rmtree(repeated)
    modules = (generated / "modules.txt").read_text(encoding="utf-8").splitlines()
    if not modules or modules[-1] != "Exact" + str(cutoff):
        raise ValueError("generated canonical conclusion differs")
    names = {
        "WeightedCover": [
            "leafOK_of_bucketOK", "blockedFromPrimes_of_leaf",
            "blockedFromPrimes_of_all_residues",
        ],
        "Reflection" + str(cutoff): ["coversFromPrimes_flip", "no_cover_of_even_profile"],
        "Witness" + str(cutoff): [
            "integer_cover", "translated_residues",
            "period_eq_prime_product", "consecutive_units",
        ],
        "Cases" + str(cutoff): ["no_cover_from_primes"],
        "Exact" + str(cutoff): [
            "cover_lower", "not_cover_upper", "cover_iff", "exact_on_interval",
        ],
    }
    audit = {
        module: [
            "Fleet687." + ("Weighted" if module == "WeightedCover" else "Exact" + str(cutoff))
            + "." + name for name in declarations
        ]
        for module, declarations in names.items()
    }
    save(target / "audit.json", audit)
    run_python(source / "check.py", generated, target / "objects", target, target / "audit.json")
    receipt = json.loads((target / "success.json").read_bytes())
    commands = json.loads((target / "commands.json").read_bytes())
    if receipt["exit"] != 0 or receipt["modules"] != len(modules) or len(commands) != len(modules):
        raise ValueError("incomplete finite certificate compilation")
    for command in commands:
        if command["exit"] != 0:
            raise ValueError("unsuccessful module in accepted packet")
        for axioms in command["axioms"].values():
            if set(axioms) - ALLOWED:
                raise ValueError("unexpected finite certificate axiom")
    return {
        "cutoff": cutoff, "Y": second["Y"], "leaf_count": leaf_count,
        "modules": len(modules), "declarations": receipt["theorems"],
        "canonical_conclusion": "Fleet687.Exact" + str(cutoff) + ".exact_on_interval",
        "certificate_sha256": sha256(certificate.read_bytes()).hexdigest(),
        "witness_sha256": sha256(witness.read_bytes()).hexdigest(),
        "exit": 0,
    }


def main():
    source, report = (Path(arg).resolve() for arg in sys.argv[1:])
    report.mkdir(parents=True, exist_ok=True)
    summary = {
        "source_commit": os.environ["GITHUB_SHA"],
        "complete": False, "accepted": {}, "failures": {},
    }
    for cutoff, leaves in CUTOFFS.items():
        started = time.monotonic()
        try:
            receipt = check_cutoff(source, report, cutoff, leaves)
            receipt["seconds"] = round(time.monotonic() - started, 3)
            summary["accepted"][str(cutoff)] = receipt
            print("Accepted cutoff", cutoff, json.dumps(receipt, sort_keys=True), flush=True)
        except Exception as error:
            summary["failures"][str(cutoff)] = type(error).__name__ + " " + str(error)
            traceback.print_exc()
        save(report / "complete.json", summary)
    summary["complete"] = not summary["failures"] and len(summary["accepted"]) == len(CUTOFFS)
    summary["exit"] = 0 if summary["complete"] else 1
    save(report / "complete.json", summary)
    if summary["exit"]:
        raise SystemExit(summary["exit"])


if __name__ == "__main__":
    main()
