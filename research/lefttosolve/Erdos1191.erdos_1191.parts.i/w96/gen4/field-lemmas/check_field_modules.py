"""Compile the selected pinned modules, saving a receipt before and after each file."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time


def run(command, limit):
    start = time.monotonic()
    try:
        proc = subprocess.run(command, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, timeout=limit)
        code, output = proc.returncode, proc.stdout
    except subprocess.TimeoutExpired as exc:
        raw = exc.stdout or b""
        code, output = 124, raw if isinstance(raw, str) else raw.decode(errors="replace")
    return {"exit": code, "seconds": round(time.monotonic() - start, 2), "output": output}


def axioms_clean(output, names):
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    remaining = output.strip()
    for name in names:
        prefix = "'" + name + "'"
        pattern = (
            re.escape(prefix) +
            r"(?: does not depend on any axioms| depends on axioms:\s*\[([^\]]*)\])"
            r"(?=\n|$)"
        )
        line = re.match(pattern, remaining)
        if line is None:
            return False
        if line.group(1) is not None:
            entries = [entry.strip() for entry in line.group(1).split(",")]
            if len(entries) != len(set(entries)) or not set(entries) <= allowed:
                return False
        remaining = remaining[line.end():].lstrip()
    return not remaining


def main():
    sources, results = (Path(s).resolve() for s in sys.argv[1:])
    manifest = json.loads((sources / "helpers.json").read_text())
    results.mkdir(exist_ok=True)
    objects = Path("FieldObjects")
    objects.mkdir(exist_ok=True)
    report = {"commit": os.environ["GITHUB_SHA"], "formal": os.environ["FORMAL"],
              "mathlib": os.environ["MATHLIB"], "lean": run(["lean", "--version"], 30), "files": {}}
    def save():
        tmp = results / "receipt.tmp"
        tmp.write_text(json.dumps(report, indent=2) + "\n")
        tmp.replace(results / "field-receipt.json")
    save()
    env = dict(os.environ)
    init = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], text=True, check=True,
                          stdout=subprocess.PIPE)
    env["LEAN_PATH"] = str(objects.resolve()) + ":" + init.stdout.strip()
    os.environ["LEAN_PATH"] = env["LEAN_PATH"]
    external = set()
    for filename in manifest:
        for line in (sources / filename).read_text().splitlines():
            if line.startswith("import ") and line[7:] + ".lean" not in manifest:
                external.add(line)
    Path("FieldWarm.lean").write_text("\n".join(sorted(external)) +
                                     "\n\n/-! Imports used by the field certificate. -/\n")
    report["warm"] = run(["lake", "lean", "FieldWarm.lean"], 480)
    save()
    if report["warm"]["exit"]:
        return 1
    unavailable = set()
    for filename, names in manifest.items():
        source = sources / filename
        module = source.stem
        row = {"sha256": hashlib.sha256(source.read_bytes()).hexdigest(), "status": "compiling"}
        report["files"][filename] = row
        missing = sorted(line[7:] for line in source.read_text().splitlines()
                         if line.startswith("import ") and line[7:] in unavailable)
        if missing:
            row.update(status="blocked", passed=False, missing_modules=missing)
            unavailable.add(module)
            save()
            print(filename, "blocked on", ", ".join(missing), flush=True)
            continue
        save()
        shutil.copyfile(source, filename)
        row["compile"] = run(["lean", "-o", str(objects / (module + ".olean")), filename], 1200)
        if row["compile"]["exit"] == 0:
            Path("FieldAudit.lean").write_text("import " + module +
                "\n\n/-! Audit the declared field-certificate theorems. -/\n\n" +
                "".join("#print axioms _root_." + n + "\n" for n in names))
            row["audit"] = run(["lean", "FieldAudit.lean"], 120)
            row["passed"] = (not row["compile"]["output"].strip() and row["audit"]["exit"] == 0
                             and axioms_clean(row["audit"]["output"], names))
        else:
            row["passed"] = False
            unavailable.add(module)
        row["status"] = "passed" if row["passed"] else "failed"
        save()
        print(filename, row["status"], row["compile"]["output"], flush=True)
        if not row["passed"] and "audit" in row:
            print(row["audit"]["output"], flush=True)
    return int(not all(row["passed"] for row in report["files"].values()))


if __name__ == "__main__":
    sys.exit(main())
