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
    summary = {"source_commit": os.environ["GITHUB_SHA"], "complete": False, "modules": {}}
    kernel = late / "admissible-components/kernel"

    def check(name, expected):
        data = (source / (name + ".lean")).read_bytes()
        if re.search(rb"\b(?:sorry|admit|axiom|sorryAx|native_decide|implemented_by|unsafe)\b", data):
            raise ValueError("disallowed source token in " + name)
        started = time.monotonic()
        compile_module(name, source, objects, report, env, expected)
        receipt = json.loads((report / (name + ".json")).read_bytes())
        for line in receipt["stdout"].splitlines():
            found = re.fullmatch(r"'(.+)' depends on axioms: \[([^\]]*)\]", line)
            if found:
                axioms = {item.strip() for item in found.group(2).split(",") if item.strip()}
                if axioms - ALLOWED:
                    raise ValueError("unexpected axiom in " + found.group(1))
        summary["modules"][name] = {
            "source_sha256": sha256(data).hexdigest(),
            "seconds": round(time.monotonic() - started, 3),
            "exit": receipt["exit"],
            "declarations": receipt["axioms"],
        }
        save(report / "complete.json", summary)

    for name in DEPENDENCIES:
        original = (kernel if name == "Component" else late) / (name + ".lean")
        shutil.copyfile(original, source / (name + ".lean"))
        check(name, EXPECTED.get(name, []))
    for gap in range(1, 8):
        subprocess.run(["node", str(kernel / "export.mjs"), str(gap), str(source)], check=True)
        subprocess.run([
            "node", str(late / "admissible-transfer/export.mjs"), str(gap), str(source)
        ], check=True)
        prefix = "Fleet687.Component.Case" + str(gap) + "."
        check("Case" + str(gap), [
            prefix + name for name in ["upper_in_normalized_period", "upper", "attainable"]
        ])
        check("Transfer" + str(gap), ["Fleet687.Progression.next_prime_bound_gap" + str(gap)])
    summary["complete"] = True
    summary["exit"] = 0
    save(report / "complete.json", summary)


if __name__ == "__main__":
    main()
