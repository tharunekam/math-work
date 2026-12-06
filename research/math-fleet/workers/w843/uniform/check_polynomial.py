"""Compile every independent input to the explicit uniform Jacobsthal interval bound."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8", newline="\n")


def main():
    worker, out = map(Path, sys.argv[1:])
    out.mkdir(parents=True)
    pin = json.loads((worker / "uniform/polynomial-kernel.json").read_bytes())
    source = out / "sources"
    source.mkdir()
    objects = out / "objects"
    checker = worker / "finite-next/check.py"
    if sha256(checker.read_bytes()).hexdigest() != pin["checker_sha256"]:
        raise ValueError("the strict original checker changed")
    commit = subprocess.check_output(["git", "-C", str(worker), "rev-parse", "HEAD"], text=True).strip()
    if commit != os.environ["GITHUB_SHA"]:
        raise ValueError("source checkout differs")
    save(out / "environment.json", {"commit": commit, "formal": pin["formal"], "mathlib": pin["mathlib"],
         "kernel": pin["kernel"], "version": subprocess.check_output(["lean", "--version"], text=True).strip()})
    result = subprocess.check_output(["node", str(worker / "uniform/polynomial-check.mjs")])
    if result != (worker / "uniform/polynomial-check.json").read_bytes():
        raise ValueError("the independent integer test changed")
    (out / "arithmetic.json").write_bytes(result)
    names = {m["module"] for m in pin["modules"]}
    if len(names) != len(pin["modules"]):
        raise ValueError("duplicate proof module")
    statuses = {}
    for item in pin["modules"]:
        module = item["module"]
        raw = (worker / item["path"]).read_bytes()
        if sha256(raw).hexdigest() != item["sha256"]:
            raise ValueError("source checksum differs for " + module)
        (source / (module + ".lean")).write_bytes(raw)
        imports = {x.decode() for x in re.findall(rb"(?m)^import[ \t]+(\w+)[ \t]*$", raw)} & names
        missing = sorted(n for n in imports if statuses.get(n, {}).get("exit") != 0)
        if missing:
            statuses[module] = {"exit": None, "blocked_imports": missing}
            print(module, "blocked by", missing, flush=True)
            continue
        individual = out / "checks" / module
        individual.mkdir(parents=True)
        (source / "modules.txt").write_text(module + "\n", encoding="utf-8", newline="\n")
        expected = {module: item["declarations"]}
        save(individual / "contract.json", expected)
        result = subprocess.run([sys.executable, "-X", "utf8", "-I", str(checker), str(source), str(objects),
            str(individual), str(individual / "contract.json")], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (individual / "driver.log").write_bytes(result.stdout)
        print(result.stdout.decode(), end="", flush=True)
        statuses[module] = {"exit": result.returncode, "source_sha256": item["sha256"]}
        if result.returncode == 0:
            verdict = json.loads((individual / "success.json").read_bytes())
            if verdict != {"modules": 1, "exit": 0, "theorems": len(item["declarations"])}:
                raise ValueError("the original checker receipt is incomplete")
            statuses[module]["declarations"] = verdict["theorems"]
    (source / "modules.txt").write_text("\n".join(m["module"] for m in pin["modules"]) + "\n", encoding="utf-8")
    complete = all(row["exit"] == 0 for row in statuses.values())
    count = sum(row.get("declarations", 0) for row in statuses.values())
    save(out / "complete.json", {"exit": 0 if complete else 1, "modules": statuses, "declarations": count})
    if not complete or count != pin["expected_declarations"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
