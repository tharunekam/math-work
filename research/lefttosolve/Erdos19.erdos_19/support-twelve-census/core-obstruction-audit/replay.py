"""Rebuild and audit the concrete obstruction and deletion certificates with Lean 4.33.1."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

folder = Path(__file__).resolve().parent
lean = os.environ.get("LEAN", "lean")
version = subprocess.check_output([lean, "--version"], text=True)
if "version 4.33.1" not in version or "819816b2" not in version:
    raise SystemExit(f"Expected the pinned Lean release, found {version.strip()}")

def compile_module(module, output, env):
    source = folder / (module + ".lean")
    target = output / (module + ".olean")
    result = subprocess.run([lean, "-j1", "-DElab.async=false", "--root", str(folder),
                             "-o", str(target), str(source)],
                            env=env, capture_output=True, text=True, check=True)
    declarations = re.findall(r"depends on axioms: \[([^\]]*)\]", result.stdout)
    if not declarations or not target.is_file():
        raise ValueError(f"Missing axiom audit or compiled module for {module}")
    for row in declarations:
        if set(row.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"Unexpected axiom in {module}: {row}")
    print(module, len(declarations), "audited declarations", flush=True)

with tempfile.TemporaryDirectory(prefix="e19-core-") as temp:
    output = Path(temp)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(output), env.get("LEAN_PATH")]))
    for module in ["CoreObstructions", "CoreNormalized", "CoreWitnessSound", "CoreDeletionCode"]:
        compile_module(module, output, env)
    for shard in range(28):
        compile_module(f"Neg{shard:02}", output, env)
        compile_module(f"Del{shard:02}", output, env)
