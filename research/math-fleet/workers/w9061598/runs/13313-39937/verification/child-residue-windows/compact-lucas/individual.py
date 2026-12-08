import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

source, output = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
data = source.read_bytes()
assert hashlib.sha256(data).hexdigest() == "4565aee7ee7bf32a704250db2685133c7c91322eecdf0b9e62868f7438437410"
raw = data.decode("utf-8")
start = raw.index("private theorem prime_mem_factors")
end = raw.index("\nend E1052FiveRank", start)
blocks = re.split(r"(?=^set_option maxHeartbeats 2000000 in$)", raw[start:end], flags=re.M)
assert len(blocks) == 26
target = Path(".lake/build/lib/lean")
target.mkdir(parents=True, exist_ok=True)
output.mkdir(parents=True, exist_ok=True)
results = []
imports = """import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime
"""
for i, block in enumerate(blocks):
    module = f"E1052LucasProfile{i:02d}"
    prelude = imports if i == 0 else f"import E1052LucasProfile{i-1:02d}\n"
    declaration = re.search(r"private theorem prime_(\d+)", block)
    symbol = "lucas_factors" if i == 0 else "prime_" + declaration[1]
    # The reported declaration was private in a single compilation unit. Its name
    # is exposed to exactly the next diagnostic module. Every proof body is original.
    text = prelude + "\nnamespace E1052LucasDiagnostics\n" + block.replace("private theorem ", "theorem ") + "\nend E1052LucasDiagnostics\n#print axioms E1052LucasDiagnostics." + symbol + "\n"
    file = Path(module + ".lean")
    file.write_text(text, encoding="utf-8")
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false", "-o", str(target / (module + ".olean")), str(file)]
    then = time.monotonic()
    try:
        result = subprocess.run(cmd, capture_output=True, timeout=150)
        stdout, stderr, rc = result.stdout, result.stderr, result.returncode
    except subprocess.TimeoutExpired as e:
        stdout, stderr, rc = e.stdout or b"", e.stderr or b"", 124
    (output / (module + ".stdout")).write_bytes(stdout)
    (output / (module + ".stderr")).write_bytes(stderr)
    print(module, symbol, rc, round(time.monotonic()-then, 2), stdout.decode("utf-8", "replace")[-1600:], flush=True)
    axioms = re.search(r"depends on axioms:\s*\[([^\]]*)\]", stdout.decode("utf-8", "replace"))
    checked = (axioms is not None and set(x.strip() for x in axioms[1].split(",") if x.strip()) <= {"propext", "Classical.choice", "Quot.sound"}) or b"does not depend on any axioms" in stdout
    results.append({"module":module, "symbol":symbol, "command":cmd, "rc":rc, "sec":round(time.monotonic()-then, 2), "checked_standard_axioms":checked})
    (output / "declarations.json").write_text(json.dumps(results, indent=2) + "\n")
    if rc or not checked:
        sys.exit(1)
