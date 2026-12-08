"""Verify the child on an immutable, two-file submission-fork tree; persist the complete native receipt."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys

work = Path.cwd()
fork = work / "checker"
formal = work / "formal"
out = work / "evidence"
out.mkdir(exist_ok=True)
child = "proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H1.R1.H1.lean"
reduction = "reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H1.R1.lean"
root = "SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture"
expected = {
    child: "061c1dd7540d6b6fb279221a882974c3781e7874",
    reduction: "a049f5f05df904e5426f3f41b9175cd979debd3f",
    "reductions/" + root + ".R1.H2.R2.lean": "4ba823558859560ac5ebbd104eeb82b2b038e402",
    "reductions/" + root + ".R1.lean": "0554d225fabe44df0201372760b1c0de36717496",
    "tools/check.sh": "811104a5e4640936c6756b6af84cebb84c13f9bc",
    "tools/lint.py": "1de1860775096b64aa201a05483e73a5b8309d61",
}

def git(*args, cwd=fork):
    return subprocess.check_output(["git", *args], cwd=cwd, text=True).strip()

def persist(name, value):
    (out / name).write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf8")

def run(name, command, env):
    proc = subprocess.run(command, cwd=fork, env=env, capture_output=True, text=True)
    (out / (name + "-stdout.txt")).write_text(proc.stdout, encoding="utf8")
    (out / (name + "-stderr.txt")).write_text(proc.stderr, encoding="utf8")
    print(name, proc.returncode, proc.stdout, proc.stderr, flush=True)
    return proc.returncode

assert git("rev-parse", "HEAD") == os.environ["CLEAN"]
assert git("rev-parse", "HEAD^{tree}") == "fb806e400246a991a030a05988c80d2bea0a5a46"
assert git("rev-parse", "HEAD^") == "bbcfc3553417915910fc35d56b7baa3d1f81c2ca"
assert git("rev-parse", "HEAD^^") == "bd86bdee34a2c77d42485717c46a7efcc55367c3"
assert git("diff", "--name-only", "HEAD^", "HEAD").splitlines() == [child]
assert sorted(git("diff", "--name-only", "HEAD^^", "HEAD").splitlines()) == sorted([child, reduction])
assert git("status", "--porcelain") == ""
for name, oid in expected.items():
    assert git("hash-object", name) == oid, name
assert git("rev-parse", "HEAD", cwd=formal) == os.environ["FORMAL"]
assert git("rev-parse", "HEAD", cwd=formal / ".lake/packages/mathlib") == os.environ["MATHLIB"]
env = os.environ | {"OMA_FC":str(formal)}
lint = [sys.executable, "-I", "tools/lint.py", child, "data/catalog.json"]
check = ["bash", "tools/check.sh", child, str(out / "child-verdict.json")]
receipt = {
    "scope": "four reciprocal progressions modulo 193 and 199 from the deposited reduction",
    "repo": "tharunekam/open-math-agents", "target": child, "fork_commit": git("rev-parse", "HEAD"),
    "tree":git("rev-parse","HEAD^{tree}"), "parent":git("rev-parse","HEAD^"), "canonical_base":git("rev-parse","HEAD^^"),
    "blobs":expected, "source_sha256":hashlib.sha256((fork / child).read_bytes()).hexdigest(),
    "lean":subprocess.check_output(["lean","--version"],cwd=formal,text=True).strip(),
    "formal":os.environ["FORMAL"], "mathlib":os.environ["MATHLIB"], "lint":lint, "command":check,
}
receipt["lint_exit"] = run("lint", lint, env)
persist("child-command.json", receipt)
if receipt["lint_exit"]:
    raise SystemExit(receipt["lint_exit"])
receipt["stock_exit"] = run("stock", check, env)
persist("child-command.json", receipt)
verdict = json.loads((out / "child-verdict.json").read_text(encoding="utf8"))
print("CHILD_STOCK_RECEIPT", json.dumps(receipt), json.dumps(verdict), flush=True)
assert receipt["stock_exit"] == 0 and verdict["verdict"] == "accepted" and not verdict["errors"]
