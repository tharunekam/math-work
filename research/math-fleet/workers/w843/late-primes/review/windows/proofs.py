"""Compile the canonical recurrence proofs and the seven accepted exact specializations."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import time

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DEPENDENCIES = [
    "TailMatching", "ProgressionTail", "LocalGap", "FourTimesPrime",
    "WheelComponent", "PacketTransfer", "UniversalPacket", "CenteredPacket",
    "PowerPacket", "PowerPacketBounds", "Component", "AdmissibleTransfer",
]
EXPECTED = {
    "UniversalPacket": [
        "Fleet687.Progression.odd_packet",
        "Fleet687.Progression.next_prime_bound_odd_packet",
        "Fleet687.Progression.next_prime_bound_exponential",
        "Fleet687.Progression.next_prime_bound_gap_quotient",
    ],
    "CenteredPacket": [
        "Fleet687.Progression.centered_packet",
        "Fleet687.Progression.next_prime_bound_centered",
    ],
    "PowerPacket": ["Fleet687.Progression.power_packet"],
    "PowerPacketBounds": ["Fleet687.Progression.next_prime_bound_power_packets"],
    "Component": [
        "Fleet687.Component." + name for name in [
            "avoidsOdd_of_check", "bounded_embedding", "bounded_rotated",
            "wheel_residue", "sound", "bounded_interval", "bounded_cut",
            "bounded_residues",
        ]
    ],
    "AdmissibleTransfer": [
        "Fleet687.Progression.survivor_row_walk",
        "Fleet687.Progression.sieve_row_admissible",
        "Fleet687.Progression.next_prime_bound_of_admissible",
    ],
}


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8", newline="\n")


def main():
    late, report = (Path(arg).resolve() for arg in sys.argv[1:])
    source, objects = report / "sources", report / "objects"
    source.mkdir(parents=True, exist_ok=True)
    objects.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join((str(objects), env.get("LEAN_PATH", "")))
    compile_module = runpy.run_path(str(late / "admissible-transfer/check.py"))["compile_module"]
    summary = {"source_commit": os.environ["GITHUB_SHA"], "complete": False, "modules": {},
               "failures": {}, "blocked": {}}
    kernel = late / "admissible-components/kernel"

    def check(name, expected):
        data = (source / (name + ".lean")).read_bytes()
        if re.search(rb"\b(?:sorry|admit|axiom|sorryAx|native_decide|implemented_by|unsafe)\b", data):
            raise ValueError("disallowed source token in " + name)
        started = time.monotonic()
        compile_module(name, source, objects, report, env, expected)
        receipt = json.loads((report / (name + ".json")).read_bytes())
        declarations = {}
        for line in receipt["stdout"].splitlines():
            found = re.fullmatch(r"'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
            if found:
                axioms = {item.strip() for item in (found.group(2) or "").split(",") if item.strip()}
                if axioms - ALLOWED or found.group(1) in declarations:
                    raise ValueError("unexpected or duplicate axiom report for " + found.group(1))
                declarations[found.group(1)] = sorted(axioms)
        requested = len(re.findall(rb"^#print\s+axioms\s+\S+", data, re.MULTILINE))
        if not requested or len(declarations) != requested or not set(expected) <= declarations.keys():
            raise ValueError("incomplete declaration audit for " + name)
        summary["modules"][name] = {
            "source_sha256": sha256(data).hexdigest(),
            "seconds": round(time.monotonic() - started, 3),
            "exit": receipt["exit"],
            "declarations": declarations,
        }
        save(report / "complete.json", summary)

    def check_available(name, expected):
        data = (source / (name + ".lean")).read_text(encoding="utf-8")
        imports = re.findall(r"^import ([A-Za-z0-9_]+)$", data, re.MULTILINE)
        unavailable = set(summary["failures"]) | set(summary["blocked"])
        blocked = sorted(unavailable.intersection(imports))
        if blocked:
            summary["blocked"][name] = blocked
            print(name, "blocked by rejected prerequisites", blocked, flush=True)
        else:
            try:
                check(name, expected)
            except ValueError as error:
                summary["failures"][name] = str(error)
                (objects / (name + ".olean")).unlink(missing_ok=True)
                print(name, "failed:", error, flush=True)
        save(report / "complete.json", summary)

    for name in DEPENDENCIES:
        original = (kernel if name == "Component" else late) / (name + ".lean")
        shutil.copyfile(original, source / (name + ".lean"))
        check_available(name, EXPECTED.get(name, []))
    for gap in range(1, 8):
        subprocess.run(["node", str(kernel / "export.mjs"), str(gap), str(source)], check=True)
        subprocess.run([
            "node", str(late / "admissible-transfer/export.mjs"), str(gap), str(source)
        ], check=True)
        prefix = "Fleet687.Component.Case" + str(gap) + "."
        check_available("Case" + str(gap), [
            prefix + name for name in ["upper_in_normalized_period", "upper", "attainable"]
        ])
        check_available("Transfer" + str(gap), ["Fleet687.Progression.next_prime_bound_gap" + str(gap)])
    summary["complete"] = not summary["failures"] and not summary["blocked"] and len(summary["modules"]) == len(DEPENDENCIES) + 14
    summary["exit"] = 0 if summary["complete"] else 1
    save(report / "complete.json", summary)
    if summary["exit"]:
        raise SystemExit(summary["exit"])


if __name__ == "__main__":
    main()
