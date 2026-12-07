"""Check the pinned original polynomial sieve and retain the independent diagnostics."""
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


def save(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8", newline="\n")


def verify_blob(path, expected):
    raw = path.read_bytes()
    actual = sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    if actual != expected:
        raise ValueError("pinned Git source changed: " + str(path))
    return raw


def main():
    source, out = map(Path, sys.argv[1:])
    out.mkdir(parents=True)
    (out / "sources").mkdir()
    pin_path = source / os.environ.get("W843_POLYNOMIAL_PIN", "windows/polynomial-pin.json")
    pin = json.loads(pin_path.read_bytes())
    save(out / "input-contract.json", pin)
    verify_blob(source / "check.py", pin["checker"])
    for name, blob in pin["models"].items():
        verify_blob(source / name, blob)
    for degree in (53, 42, 30):
        result = subprocess.check_output(["node", str(source / "block-sieve.mjs"), "--" + str(degree)])
        if result != (source / f"block-sieve-{degree}.json").read_bytes():
            raise ValueError(f"independent integer replay differs at degree {degree}")
        (out / f"integer-{degree}.json").write_bytes(result)
    known = {module["name"] for module in pin["modules"]}
    if len(known) != len(pin["modules"]):
        raise ValueError("duplicate module")
    records = {}
    for module in pin["modules"]:
        name = module["name"]
        path = source / (name + ".lean")
        raw = verify_blob(path, module["blob"])
        shutil.copyfile(path, out / "sources" / path.name)
        imports = {i.decode() for i in re.findall(rb"(?m)^import\s+(\w+)\s*$", raw)} & known
        missing = sorted(i for i in imports if records.get(i, {}).get("exit") != 0)
        if missing:
            records[name] = {"exit": None, "blocked_imports": missing}
            print(name, "blocked by", missing, flush=True)
            continue
        command = [sys.executable, "-X", "utf8", "-I", str(source / "check.py"), str(path), str(out)]
        checked = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (out / (name + ".driver.log")).write_bytes(checked.stdout)
        print(name, checked.returncode, checked.stdout.decode("utf-8"), flush=True)
        records[name] = {"exit": checked.returncode, "source_sha256": sha256(raw).hexdigest()}
        if checked.returncode == 0:
            detail = json.loads((out / (name + ".json")).read_bytes())
            if (detail["exit"] != 0 or detail["sha256"] != records[name]["source_sha256"]
                    or detail["sha256"] != module["sha256"]
                    or len(detail["theorems"]) != module["expected_axiom_reports"]
                    or len(detail["olean_sha256"]) != 64):
                raise ValueError("incomplete original module receipt: " + name)
            records[name]["theorems"] = list(detail["theorems"])
    passed = all(record["exit"] == 0 for record in records.values())
    target_module = pin.get("target_module", "BlockThirty")
    if target_module not in known:
        raise ValueError("unknown target module")
    full = passed and pin["target"] in records[target_module].get("theorems", [])
    result = {"complete": full, "exit": 0 if full else 1, "modules": records,
              "named_theorems": sum(len(row.get("theorems", [])) for row in records.values())}
    if full and result["named_theorems"] != pin["total_axiom_reports"]:
        raise ValueError("incomplete final axiom inventory")
    save(out / "complete.json", result)
    if not full:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
