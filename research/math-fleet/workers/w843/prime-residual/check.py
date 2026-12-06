"""Compose the exactly checked Ingham window with the canonical first-half residual."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

worker, results = (Path(s).resolve() for s in sys.argv[1:3])
variant = sys.argv[3] if len(sys.argv) > 3 else "21/32"
if variant not in {"21/32", "29/45"}:
    raise ValueError("unknown gap theorem")
required_gap = ("Fleet687.Ingham.prime_gap_twenty_one_thirty_seconds" if variant == "21/32"
                else "Fleet687.Ingham.prime_gap_29_over_45")
source = results / "sources"
objects = results / "objects"
prior = json.loads((results / "receipt.json").read_bytes())
if (prior.get("exit") != 0 or required_gap not in prior["axioms"]
        or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in prior["lean"]):
    raise ValueError("earlier canonical density proof failed")
environment = dict(os.environ, LEAN_PATH=str(objects) + os.pathsep + os.environ.get("LEAN_PATH", ""))
modules = [
    [
        "PrimeWindows",
        "ba2f9c0602eb6e480969a1b327293cb0ddc776e24d4b10f594b84cad75fbca96",
        [
            "Fleet687.PrimeWindows.natural_gap_of_window",
            "Fleet687.PrimeWindows.natural_gap_of_epsilon",
            "Fleet687.PrimeWindows.primorial_window_of_gap"
        ]
    ],
    [
        "PrimeResidual",
        "b67250d30d26c80dd7289c64bcf812aa9ba2107a3a29f8cff7a51a1dd1cc8186",
        [
            "Fleet687.PrimeWindows.canonical_residual_iff_far"
        ]
    ],
    [
        "InghamResidual",
        "a3e834f9809fb811ae7a61dda952a638715b85bfbf1e7908e4320495eb478a77",
        [
            "Fleet687.Ingham.primorial_residual_twenty_one_thirty_seconds"
        ]
    ]
]
if variant == "29/45":
    modules[-1] = ["InghamResidual29", "655e74411d481fa1d3fd564cd73a9e1dee9a0f62d570fa236c1c1d8bfc89202b", ["Fleet687.Ingham.primorial_residual_29_over_45"]]
records = []
for module, digest, names in modules:
    directory = "prime-windows" if module == "PrimeWindows" else "prime-residual"
    path = source / (module + ".lean")
    shutil.copyfile(worker / directory / path.name, path)
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != digest or re.search(rb"\b(sorry|admit|axiom|sorryAx|native_decide|implemented_by)\b", raw):
        raise ValueError("source differs: " + module)
    obj = objects / (module + ".olean")
    command = ["lean", "-j1", "-DwarningAsError=true", "--root=" + str(source), "-o", str(obj), str(path)]
    compiled = subprocess.run(command, env=environment, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (results / ("residual-" + module + ".log")).write_bytes(compiled.stdout)
    log = compiled.stdout.decode()
    print(module, compiled.returncode, log, flush=True)
    if compiled.returncode or "warning:" in log or "sorryAx" in log:
        raise RuntimeError("original kernel diagnostic: " + module)
    axioms = {}
    for name in names:
        found = re.findall("'" + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
        if len(found) != 1:
            raise ValueError("missing original report for " + name)
        axioms[name] = sorted(value.strip() for value in found[0].split(",") if value.strip())
        if set(axioms[name]) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError("unexpected dependency " + name)
    records.append({"module":module,"source_sha256":digest,"object_sha256":sha256(obj.read_bytes()).hexdigest(),
                    "command":command,"exit":compiled.returncode,"axioms":axioms})
    (results / "residual.json").write_text(json.dumps(records,indent=2) + "\n")
