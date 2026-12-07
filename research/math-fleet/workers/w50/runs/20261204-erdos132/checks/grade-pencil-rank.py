"""Check the production ranking proof and its order-dual version on stock Lean."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ws = Path(os.environ["GITHUB_WORKSPACE"])
packet = Path("research/math-fleet/workers/w50/runs/20261204-erdos132/certificates/pinned-pencils")
sources = ws / "evidence" / packet
out = ws / "ranking-result"
out.mkdir(exist_ok=True)
mathlib_sha = subprocess.check_output(
    ["git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD"], text=True).strip()
assert mathlib_sha == "0df444a360eaa60ab8c11dca51a86af692955474"
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert "4.33.1" in version
env = os.environ.copy()
env["LEAN_PATH"] = os.pathsep.join(str(Path(s).resolve()) for s in
                                   env.get("LEAN_PATH", "").split(os.pathsep) if s)
declarations = ["mem_top", "card_top", "card_ends_le", "mem_ends_of_top"]
records = {}
for name, imports in [("Ranking", ["Mathlib.Data.Finset.Max", "Mathlib.Data.Real.Basic"]),
                      ("RankingOrder", ["Mathlib.Data.Finset.Max"])]:
    original = (sources / (name + ".lean")).read_bytes()
    text = original.decode()
    assert text.startswith("import Mathlib\n")
    narrowed = "".join("import " + mod + "\n" for mod in imports) + text[len("import Mathlib\n"):]
    assert "\n".join(narrowed.splitlines()[len(imports):]) == "\n".join(text.splitlines()[1:])
    traced = narrowed + "\n" + "\n".join("#print axioms PinnedPencils." + d for d in declarations) + "\n"
    source = out / (name + ".lean")
    source.write_text(traced)
    command = ["lean", "-j1", "-o", name + ".olean", source.name]
    p = subprocess.run(command, cwd=out, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    stdout = p.stdout.decode(errors="replace")
    (out / (name + ".log")).write_text(stdout)
    used = dict((decl, [x.strip() for x in xs.split(",") if x.strip()]) for decl, xs in
                re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", stdout, re.M))
    used.update((decl, []) for decl in re.findall(r"^'([^']+)' does not depend on any axioms", stdout, re.M))
    passed = (p.returncode == 0 and set(used) == {"PinnedPencils." + x for x in declarations}
              and all(set(xs) <= {"propext","Classical.choice","Quot.sound"} for xs in used.values()))
    records[name] = dict(original_sha256=hashlib.sha256(original).hexdigest(), imports=imports,
                         checked_sha256=hashlib.sha256(source.read_bytes()).hexdigest(), command=command,
                         exit=p.returncode, axioms=used, passed=bool(passed))
    print(name, p.returncode, stdout, flush=True)
    (out / "receipt.json").write_text(json.dumps(dict(commit=os.environ["GITHUB_SHA"],
       formal_project="9097e2f90e66d2f6244209cb1c07f7120d17ec53", mathlib=mathlib_sha,
       version=version, modules=records), indent=2) + "\n")
raise SystemExit(0 if all(x["passed"] for x in records.values()) else 1)
