"""Stock kernel verification of the clean four-site core and two signed integer obstructions."""
import hashlib
import json
import os
import re
import shutil
import subprocess
from pathlib import Path

source = Path(__file__).resolve().parent
output = source / "small-grade"
output.mkdir(exist_ok=True)
files = [["atlas/ExceptionalNine.lean","c3bfb7e1e35540f722c1d00744d5e2c81bfa6d2dd514f530571742fd0d940c5b"],["atlas/ExceptionalCharts.lean","a10675fc847721f52e105b010d5a72ac0f98bad956f092be16beed14aa54d467"],["FourOrdinaryCore.lean","0db03c6d0bd33eaa9f772989efa9a413a4d2d659a739f2eb76690403b79d5d34"],["regular/HeptagonAxisArithmetic.lean","550b8652b85a06a3f875c24a90f46c12731ff575e74aa7e8570e61cd443dd571"],["regular/HexagonDiameterArithmetic.lean","61226c998cac8928c210dc45490765eabb2ff96894edc0057fb52ee97ecae4d6"]]
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
environment = dict(os.environ, LEAN_PATH=str(output) + os.pathsep + os.environ.get("LEAN_PATH", ""))
receipt = {"version": version, "files": []}

for relative, digest in files:
    path = source / relative
    assert hashlib.sha256(path.read_bytes()).hexdigest() == digest
    assert not re.search(r"\b(axiom|sorry|admit|unsafe|native_decide)\b", path.read_text())
    local = output / path.name
    shutil.copyfile(path, local)
    name = path.stem + ".olean"
    command = ["lean", "-j1", "-o", name, local.name]
    print("+", " ".join(command), flush=True)
    run = subprocess.run(command, cwd=output, env=environment, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, encoding="utf-8")
    print(run.stdout, flush=True)
    (output / (local.stem + ".log")).write_text(run.stdout, encoding="utf-8")
    run.check_returncode()
    assert not re.search(r"\b(sorryAx|Lean\.ofReduceBool|warning:|error:)\b", run.stdout)
    for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", run.stdout):
        assert {a.strip() for a in group.split(",") if a.strip()} <= {"propext", "Classical.choice", "Quot.sound"}
    receipt["files"].append({"source": relative, "sha256": digest, "command": command,
                             "stdout": run.stdout, "exit_code": run.returncode,
                             "object_sha256": hashlib.sha256((output / name).read_bytes()).hexdigest()})
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
