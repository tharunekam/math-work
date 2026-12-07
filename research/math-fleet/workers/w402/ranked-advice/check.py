"""Rebuild the two original compact advice formats and check every state."""
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys

here = Path(__file__).resolve().parent
manifest = json.loads((here/"expected.json").read_text())
output = Path("advice-replay").resolve()
output.mkdir(exist_ok=True)
subprocess.run(["g++", "-std=c++20", "-O3", "-Wall", "-Wextra",
                str(here/"generate.cpp"), "-o", str(output/"generate")], check=True)
records = []
for label, options, suffix in [("grouped", [], "advice"), ("singletons", ["--singletons"], "singleton")]:
    totals = 0
    for index in reversed(range(len(manifest["distances"]))):
        distance = manifest["distances"][index]
        stem = output/(suffix+"-"+str(distance))
        generator = subprocess.run([str(output/"generate"), str(distance), str(int(bool(options))),
                                    str(stem)+".raw", str(stem)+".bin"], check=True,
                                   text=True, stdout=subprocess.PIPE)
        generated = json.loads(generator.stdout)
        if generated["states"] != manifest[label]["states"][index] or generated["bytes"] != manifest[label]["bytes"][index]:
            raise ValueError(f"Original reference differs: {label} {distance} {generated}")
        python = subprocess.run([sys.executable, str(here/"replay.py"), str(output), str(distance), *options],
                                check=True, text=True, stdout=subprocess.PIPE)
        checked = json.loads(python.stdout)
        if (generated["states"], generated["bits"], generated["bytes"]) != (checked["nodes"], checked["bits"], checked["bytes"]):
            raise ValueError(f"Replay differs: {label} {distance}")
        assert checked["sha256"] == manifest[label]["hashes"][index]
        if label == "grouped":
            assert checked["raw_sha256"] == manifest[label]["original_explicit_pivots"][index]
        totals += checked["bits"]
        row={"format":label, "generator":generated, "independent":checked}
        stem.with_suffix(".json").write_text(json.dumps(row, indent=2)+"\n")
        print(json.dumps(row), flush=True)
        records.append(row)
    if totals != manifest[label]["bits_total"]:
        raise ValueError(f"Bit count differs: {label} {totals}")
report = dict(source_commit=os.environ.get("GITHUB_SHA"), host=platform.platform(), python=sys.version,
              generator_sha256=hashlib.sha256((here/"generate.cpp").read_bytes()).hexdigest(),
              verifier_sha256=hashlib.sha256((here/"replay.py").read_bytes()).hexdigest(), records=records)
(output/"report.json").write_text(json.dumps(report, indent=2)+"\n")
