"""Replay the byte-identical vacuum-gap results in a clean temporary object directory."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

package = Path(__file__).resolve().parent
manifest = json.loads((package / "kernel-receipt.json").read_text())
repository = Path(subprocess.check_output(
    ["git", "-C", str(package), "rev-parse", "--show-toplevel"], text=True
).strip())
version = subprocess.check_output(["lean", "--version"], text=True).strip()
if "4.33.1" not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
    raise SystemExit(f"Unexpected compiler: {version}")
print(version, flush=True)
expected = {x["theorem"]: x["axioms"] for x in manifest["audits"]}
seen = set()
with tempfile.TemporaryDirectory(prefix="rule30-vacuum-") as temporary:
    stage = Path(temporary)
    env = dict(os.environ, LEAN_PATH=str(stage))
    for row in manifest["modules"]:
        name = row["module"]
        data = (repository / row["clean_path"]).read_bytes()
        digest = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        if digest != row["git_blob"]:
            raise SystemExit(f"Source mismatch: {name}")
        source = stage / f"{name}.lean"
        source.write_bytes(data)
        cmd = ["lean", "-j1", "-M2200", "-DwarningAsError=true", "-o", f"{name}.olean", source.name]
        result = subprocess.run(cmd, cwd=stage, env=env, capture_output=True, text=True)
        output = result.stdout + result.stderr
        print(f"$ {' '.join(cmd)}\n{output}", end="", flush=True)
        if result.returncode or not (stage / f"{name}.olean").is_file():
            raise SystemExit(result.returncode or 1)
        if any(x in output for x in ("error:", "warning:", "sorryAx")):
            raise SystemExit(f"Checker diagnostics in {name}")
        decls = re.findall(r"^#print axioms (\S+)\s*$", source.read_text(), re.M)
        audits = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", output, re.M)
        if [n for n, _ in audits] != decls:
            raise SystemExit(f"Incomplete axiom output: {name}")
        for decl, raw in audits:
            actual = raw.split(", ") if raw else []
            if expected.get(decl) != actual:
                raise SystemExit(f"Axiom mismatch: {decl}")
            seen.add(decl)
if seen != set(expected):
    raise SystemExit("Incomplete manifest")
print(f"Passed {len(manifest['modules'])} modules and {len(seen)} axiom audits.")
