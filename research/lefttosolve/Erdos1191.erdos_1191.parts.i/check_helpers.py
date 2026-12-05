"""Compile the W69 helper files and check the axioms of each named declaration."""

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

sources = Path(sys.argv[1]).resolve()
results = Path(sys.argv[2]).resolve()
manifest = json.loads((sources / "helpers.json").read_text())
allowed = {"propext", "Classical.choice", "Quot.sound"}


def run(command):
    proc = subprocess.run(command, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return {"command": command, "exit": proc.returncode, "output": proc.stdout}


def verify_axioms(output, names):
    logical_lines = re.sub(r"\n[ \t]+", " ", output).splitlines()
    lines = [line.strip() for line in logical_lines if line.strip()]
    if len(lines) != len(names):
        return False
    for name, line in zip(names, lines, strict=True):
        if line == f"'{name}' does not depend on any axioms":
            continue
        match = re.fullmatch(re.escape(f"'{name}' depends on axioms: ") + r"\[([^\]]*)\]", line)
        if not match or not set(match[1].split(", ")) <= allowed:
            return False
    return True


report = {"commit": os.environ["GITHUB_SHA"], "lean": run(["lean", "--version"]),
          "formal_conjectures": os.environ["FORMAL"], "mathlib": os.environ["MATHLIB"], "files": {}}
imports = set()
for filename in manifest:
    imports.update(line for line in (sources / filename).read_text().splitlines() if line.startswith("import "))
external = [line for line in sorted(imports) if line.removeprefix("import ") + ".lean" not in manifest]
Path("W69Warm.lean").write_text("\n".join(external) + "\n")
warm = run(["lake", "lean", "W69Warm.lean"])
if warm["exit"]:
    sys.exit(warm["output"])

objects = Path("W69Objects")
objects.mkdir(exist_ok=True)
for filename, names in manifest.items():
    src = sources / filename
    shutil.copyfile(src, filename)
    module = Path(filename).stem
    compile_result = run(["lake", "env", "bash", "-c",
                          'export LEAN_PATH="$PWD/W69Objects${LEAN_PATH:+:$LEAN_PATH}"; exec lean -o "$1" "$2"',
                          "check", str(objects / (module + ".olean")), filename])
    file_result = {"sha256": hashlib.sha256(src.read_bytes()).hexdigest(), "compile": compile_result}
    if compile_result["exit"] == 0:
        Path("W69Audit.lean").write_text(f"import {module}\n\nset_option pp.width 1000\n\n/-! # Axiom report for {module} -/\n\n" +
                                        "".join(f"#print axioms _root_.{name}\n" for name in names))
        audit = run(["lake", "env", "bash", "-c",
                     'export LEAN_PATH="$PWD/W69Objects${LEAN_PATH:+:$LEAN_PATH}"; exec lean W69Audit.lean'])
        file_result["audit"] = audit
        file_result["passed"] = (
            not compile_result["output"].strip()
            and audit["exit"] == 0
            and verify_axioms(audit["output"], names)
        )
    else:
        file_result["passed"] = False
    report["files"][filename] = file_result
    print(filename, compile_result["output"], file_result.get("audit", {}).get("output", ""), flush=True)

receipt = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
(results / "helper-receipt.json").write_text(receipt)
print("BEGIN W69 RECEIPT")
print(receipt, end="")
print("END W69 RECEIPT")
sys.exit(0 if all(row["passed"] for row in report["files"].values()) else 1)
