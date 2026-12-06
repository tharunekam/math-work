"""Compile the actual source and check every advertised declaration's axioms."""

from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys


def main():
    source, report = map(Path, sys.argv[1:])
    modules = {
        "TailMatching": ("Fleet687.Tail", ["cover_iff_rainbow", "maximum_coverage", "three_span"]),
        "QuadraticResidual": ("Fleet687.Quadratic", ["residual_iff_eventual", "residual_of_little_o"]),
    }
    module = source.stem
    namespace, theorems = modules[module]
    data = source.read_bytes()
    if re.search(rb"\b(sorry|admit|axiom|sorryAx|native_decide)\b", data):
        raise ValueError(f"invalid declaration in {source.name}")
    obj = report / (module + ".olean")
    args = ["lean", "-j1", "-DwarningAsError=true", "--root=" + str(source.parent), "-o", str(obj), str(source)]
    result = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = result.stdout.decode()
    (report / (module + ".log")).write_text(output)
    print(output, end="")
    receipt = {
        "source": source.name,
        "sha256": sha256(data).hexdigest(),
        "command": args,
        "exit": result.returncode,
        "theorems": {},
    }
    permitted = {"propext", "Classical.choice", "Quot.sound"}
    if result.returncode == 0 and "sorryAx" not in output and "uses 'sorry'" not in output:
        for theorem in theorems:
            name = namespace + "." + theorem
            pattern = "'" + re.escape(name) + r"' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)"
            matches = re.findall(pattern, output)
            if len(matches) != 1:
                raise ValueError("missing axiom report: " + name)
            axioms = {a.strip() for a in matches[0].split(",") if a.strip()}
            if not axioms <= permitted:
                raise ValueError(str(axioms - permitted))
            receipt["theorems"][name] = sorted(axioms)
        receipt["olean_sha256"] = sha256(obj.read_bytes()).hexdigest()
    (report / (module + ".json")).write_text(json.dumps(receipt, indent=2) + "\n")
    if result.returncode or len(receipt["theorems"]) != len(theorems):
        raise SystemExit(result.returncode or 1)


if __name__ == "__main__":
    main()
