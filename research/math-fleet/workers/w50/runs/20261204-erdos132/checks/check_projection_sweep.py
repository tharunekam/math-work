from pathlib import Path
import hashlib
import re
import shutil
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
scratch = Path.cwd() / "sweep-kernel"
scratch.mkdir(exist_ok=True)
version = subprocess.run(["lean", "--version"], capture_output=True, text=True, check=True).stdout.strip()
print(version, flush=True)
if "4.33.1" not in version:
    raise SystemExit("unexpected toolchain")
allowed = {"propext", "Classical.choice", "Quot.sound"}
failed = False
sources = ["ProjectionSweepBarrier", "ProjectionSweepMass"]
for name in sources:
    source = root / "finite" / (name + ".lean")
    dest = scratch / source.name
    shutil.copyfile(source, dest)
    raw = dest.read_text(encoding="utf-8")
    declared = re.findall(r"^#print axioms (\S+)$", raw, re.M)
    if not declared or re.search(r"(?m)^\s*(axiom|opaque)\s|\b(?:sorry|admit|native_decide)\b", raw):
        raise SystemExit("invalid research source " + name)
    print("::group::" + name, flush=True)
    print(hashlib.sha256(dest.read_bytes()).hexdigest() + "  " + source.name, flush=True)
    command = ["lean", "-o", name + ".olean", source.name]
    print(" ".join(command), flush=True)
    process = subprocess.run(command, cwd=scratch, capture_output=True, text=True, encoding="utf-8", errors="replace")
    out = process.stdout + process.stderr
    print(out, end="" if out.endswith("\n") else "\n", flush=True)
    print("Lean exit " + str(process.returncode), flush=True)
    valid = process.returncode == 0 and not re.search(r"(?mi)^.*\b(?:error|warning):", out)
    for declaration in declared:
        probe = re.escape("'" + declaration + "'")
        matches = re.findall(probe + r" depends on axioms: \[([^\]]*)\]", out)
        independent = re.search(probe + r" does not depend on any axioms", out)
        if independent:
            continue
        if len(matches) != 1 or not {a.strip() for a in matches[0].split(",")}.issubset(allowed):
            valid = False
    if valid:
        print("Axiom audit passed for " + source.name, flush=True)
    else:
        failed = True
        print("Axiom audit failed for " + source.name, flush=True)
    print("::endgroup::", flush=True)
sys.exit(1 if failed else 0)
