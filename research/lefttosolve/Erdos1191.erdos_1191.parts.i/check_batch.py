"""Check changed Lean modules on a pinned runner, reusing only verified dependency chains."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess


def command(argv):
    p = subprocess.run(argv, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return {"command": argv, "exit": p.returncode, "output": p.stdout}


def digest(source):
    return hashlib.sha256(source).hexdigest()


def clean_audit(names, result):
    lines = re.sub(r"\n[ \t]+", " ", result["output"]).splitlines()
    if result["exit"] or len(lines) != len(names):
        return False
    for name, line in zip(names, lines, strict=True):
        allow = {"propext", "Classical.choice", "Quot.sound"}
        if line == f"'{name}' does not depend on any axioms":
            continue
        m = re.fullmatch(re.escape(f"'{name}' depends on axioms: ") + r"\[([^\]]*)\]", line)
        if not m or not set(m.group(1).split(", ")) <= allow:
            return False
    return True


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("result", type=Path)
    parser.add_argument("revision")
    args = parser.parse_args()
    args.result.mkdir(parents=True, exist_ok=True)
    objects = Path("W69Objects").resolve()
    objects.mkdir(exist_ok=True)
    audits = Path("W69Audits").resolve()
    audits.mkdir(exist_ok=True)
    cache_path = objects / "records.json"
    cache = json.loads(cache_path.read_text()) if cache_path.exists() else {}
    manifest = json.loads((args.source / "helpers.json").read_text())
    for file, names in manifest.items():
        if not re.fullmatch(r"W(?:69|96)[A-Za-z0-9]+\.lean|Root\.lean", file):
            raise ValueError(f"Invalid module filename {file}")
        if not names or not all(re.fullmatch(r"[A-Za-z0-9_.]+", n) for n in names):
            raise ValueError(f"Invalid audit declaration in {file}")
    modules = {Path(f).stem: f for f in manifest}
    dependencies = {}
    external = set()
    hashes = {}
    for file in manifest:
        data = (args.source / file).read_bytes()
        Path(file).write_bytes(data)
        hashes[file] = digest(data)
        imports = [line[7:].strip() for line in data.decode().splitlines() if line.startswith("import ")]
        dependencies[file] = [modules[m] for m in imports if m in modules]
        external.update(m for m in imports if m not in modules)
    warm_path = Path("W69Warm.lean")
    warm_path.write_text("".join(f"import {m}\n" for m in sorted(external)))
    warm = command(["lake", "lean", warm_path.name])
    if warm["exit"]:
        raise RuntimeError(warm["output"])
    env_cmd = ["lake", "env", "bash", "-c",
               'export LEAN_PATH="$PWD/W69Objects${LEAN_PATH:+:$LEAN_PATH}"; exec lean "$@"', "check"]
    records = {}
    keys = {}

    def check(file):
        module = Path(file).stem
        key = digest(json.dumps([hashes[file], manifest[file], [keys[d] for d in dependencies[file]]]).encode())
        keys[file] = key
        obj = objects / (module + ".olean")
        if any(not records[d]["passed"] for d in dependencies[file]):
            return {"sha256": hashes[file], "passed": False, "skipped_dependencies": [
                d for d in dependencies[file] if not records[d]["passed"]]}
        if cache.get(file, {}).get("key") == key and obj.exists():
            return cache[file]["record"]
        obj.unlink(missing_ok=True)
        cmp = command(env_cmd + ["-o", str(obj), file])
        record = {"sha256": hashes[file], "compile": cmp, "passed": False}
        if cmp["exit"] == 0:
            audit_path = audits / (module + "Audit.lean")
            audit_path.write_text(f"import {module}\n\nset_option pp.width 1000\n\n/-! # Axiom audit -/\n\n" +
                                  "".join(f"#print axioms _root_.{n}\n" for n in manifest[file]))
            audit = command(env_cmd + [str(audit_path)])
            record.update(audit=audit, passed=not cmp["output"].strip() and clean_audit(manifest[file], audit))
        if record["passed"]:
            cache[file] = {"key": key, "record": record}
        return record

    with ThreadPoolExecutor(max_workers=2) as pool:
        while len(records) < len(manifest):
            ready = [f for f in manifest if f not in records and all(d in records for d in dependencies[f])]
            if not ready:
                raise ValueError("Module dependency cycle")
            for file, result in zip(ready, pool.map(check, ready), strict=True):
                records[file] = result
                print(file, "passed" if result["passed"] else result.get("compile", {}).get("output",
                      "waiting for " + ", ".join(result.get("skipped_dependencies", []))), flush=True)
    cache_path.write_text(json.dumps(cache))
    report = {"commit": args.revision, "lean": command(["lean", "--version"]),
              "formal_conjectures": os.environ["FORMAL"], "mathlib": os.environ["MATHLIB"],
              "files": {f: records[f] for f in manifest}, "passed": all(v["passed"] for v in records.values())}
    (args.result / "helper-receipt.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    print("Verified" if report["passed"] else "Corrections required", args.revision, flush=True)


if __name__ == "__main__":
    main()
