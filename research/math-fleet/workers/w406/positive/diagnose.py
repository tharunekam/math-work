"""Capture later generic proof diagnostics after the strict canonical job has already failed."""
import json
from pathlib import Path
import re
import subprocess
import sys

def main():
    top = Path(sys.argv[1]).resolve()
    evidence = top/"evidence"
    request = evidence/"research/math-fleet/workers/w114/checker/development-request.json"
    formal = top/"formal"
    lib = formal/".lake/build/lib/lean"
    logdir = top/"results"/"downstream-diagnostics"
    logdir.mkdir(parents=True, exist_ok=True)
    targets = {"PositiveBudget", "PositiveWeights", "PositiveReflection", "PositiveReflectionRows"}
    for module in json.loads(request.read_text())["modules"]:
        name = module["name"]
        if name.split(".")[-1] not in targets:
            continue
        rel = Path(*name.split("."))
        obj = (lib/rel).with_suffix(".olean")
        if obj.exists():
            continue
        raw = (evidence/module["path"]).read_bytes()
        deps = re.findall(r"^import\s+(MathFleet\.[.\w]+)", raw.decode(), re.MULTILINE)
        missing = [d for d in deps if not (lib/Path(*d.split("."))).with_suffix(".olean").exists()]
        if missing:
            print(f"{name}: waiting on {', '.join(missing)}", flush=True)
            continue
        source = (formal/rel).with_suffix(".lean")
        source.parent.mkdir(parents=True, exist_ok=True)
        obj.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes(raw)
        command = ["lake","env","lean","-DwarningAsError=false","-o",str(obj),str(source)]
        result = subprocess.run(command, cwd=formal, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True, check=False)
        (logdir/(name+".log")).write_text(result.stdout)
        print(f"{name}: diagnostic exit {result.returncode}\n{result.stdout}", flush=True)
if __name__ == "__main__":
    main()
