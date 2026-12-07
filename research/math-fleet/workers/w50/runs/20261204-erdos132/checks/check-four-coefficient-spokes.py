from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import sys

root = Path(__file__).resolve().parent.parent
receipt = Path("results").resolve()
receipt.mkdir(exist_ok=True)
work = Path("spoke-work").resolve()
work.mkdir(exist_ok=True)
environment = {**os.environ, "LEAN_PATH": str(work)}
version = subprocess.check_output(["lean", "--version"], text=True).strip()
commit = subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()
if "4.33.1" not in version or "819816b2" not in version:
    raise SystemExit("Unexpected native Lean release: " + version)
first = int(sys.argv[1])
sources = [root / "finite" / (name + ".lean") for name in ["FourCoefficient", "FieldSpoke"]]
sources += [root / "certificates" / "eleven-core" / "spoke-lean" / ("FieldSpokePage%d.lean" % n)
            for n in range(first, first + 4)]
for source in sources:
    local = work / source.name
    shutil.copyfile(source, local)
    cmd = ["lean", "-j1", "-s", "65536", "-o", source.stem + ".olean", source.name]
    process = subprocess.run(cmd, cwd=work, env=environment, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace")
    output = process.stdout
    print(source.name, process.returncode, output, flush=True)
    record = {"research_commit": commit, "version": version, "source": source.name,
              "source_sha256": hashlib.sha256(local.read_bytes()).hexdigest(), "command": cmd,
              "exit_status": process.returncode, "stdout": output}
    (receipt / (source.stem + ".json")).write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    if process.returncode or any(marker in output for marker in ["sorryAx", "warning:", "error:"]):
        raise SystemExit(1)
    reports = [line for line in output.splitlines() if "depends on axioms:" in line
               or "does not depend on any axioms" in line]
    if len(reports) != source.read_text(encoding="utf-8").count("#print axioms"):
        raise SystemExit("Incomplete axiom reports in " + source.name)
    for line in reports:
        if "depends on axioms:" in line:
            axioms = line.partition("depends on axioms:")[2].strip().strip("[]").split(",")
            if set(a.strip() for a in axioms) - {"propext", "Classical.choice", "Quot.sound"}:
                raise SystemExit("Unexpected axiom in " + line)
