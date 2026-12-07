"""Compare the certified supplier search to @astandrik's registered FastSharp recurrence."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
import urllib.request

SOURCE = Path(__file__).resolve().parent
OUT = Path(os.environ["BENCH_OUTPUT"]).resolve()
OUT.mkdir(parents=True, exist_ok=True)
os.chdir(OUT)
os.environ["LEAN_PATH"] = str(OUT) + os.pathsep + os.environ.get("LEAN_PATH", "")
ANCESTOR_SHA = "196428000443619794f4e4269cdadbf52e64c37e5f88a8f9eb706d5fef4d3460"
ANCESTOR = "reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.lean"
BASE = "602a359277cbea9e8b1535fa5bc31043dcda33dc"
url = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{BASE}/{ANCESTOR}"
with urllib.request.urlopen(url, timeout=60) as response:
    body = response.read()
assert hashlib.sha256(body).hexdigest() == ANCESTOR_SHA
ancestor = body.decode()
reference = ancestor[ancestor.index("section -- FastSharp\n"):ancestor.index("section -- FastSharpEq")]
preamble = """import Init

namespace TernaryCheck
private abbrev Cand := Nat × List Nat × Nat
private abbrev State := Nat × Nat × List Nat × Nat × Nat
end TernaryCheck
"""
four = (SOURCE / "FourNextPrimes.lean").read_text()
table = four[four.index("private def tab :"):four.index("set_option maxRecDepth", four.index("private def tab :"))].replace("ℕ", "Nat")
sparse = (SOURCE / "SparseTransport1024.lean").read_text()
sparse = sparse[sparse.index("namespace Prefix991.SupplierRows"):]
sparse = "\n".join(row for row in sparse.split("\n") if not row.startswith("open private "))
opts = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
sample = "[] 1058371544976218135483248080322560 660822656651047639230394689801035 [8191,4127,3061,991,127,73,23] 8191 5"
wrapper = """
noncomputable abbrev benchmark (fr : List (Nat × Nat × List Nat × Nat × Nat))
    (n d : Nat) (ts : List Nat) (h sp : Nat) : Nat :=
  FastSharp.runOf 12 8 88 tab fr n d ts h sp
"""
Path("Reference.lean").write_text(preamble + reference + table + wrapper)
Path("Sparse.lean").write_text(preamble + reference + sparse)
Path("Reference1605.lean").write_text("import Reference\n" + opts + "theorem countReference : benchmark " + sample + " = 1605 := by decide +kernel\n#print axioms countReference\n")
Path("Sparse1605.lean").write_text("import Sparse\n" + table + opts + "theorem countSparse : Prefix991.SupplierRows.runOf 12 8 88 tab " + sample + " = 1605 := by decide +kernel\n#print axioms countSparse\n")
Path("Thirteen.lean").write_text("import Reference\n" + (SOURCE / "four-next-primes-arithmetic.lean.inc").read_text())
lean = subprocess.check_output(["lean", "--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in lean, lean
good = {}
for name, prereq, module in [("Reference",None,True),("Reference1605","Reference",False),("Thirteen","Reference",False),("Sparse",None,True),("Sparse1605","Sparse",False)]:
    if prereq and not good.get(prereq):
        good[name] = False
        continue
    command = ["lean", "-j1"] + (["-o", name+".olean"] if module else []) + [name+".lean"]
    start = time.monotonic()
    result = subprocess.run(["timeout","1800",*command],capture_output=True,text=True)
    good[name] = result.returncode == 0
    report = dict(case=name, command=command, lean=lean, upstream=BASE, sourceSHA256=hashlib.sha256(Path(name+".lean").read_bytes()).hexdigest(), head=os.environ.get("GITHUB_SHA"), exit=result.returncode, stdout=result.stdout, stderr=result.stderr, elapsedSeconds=time.monotonic()-start)
    print(json.dumps(report,ensure_ascii=False),flush=True)
    Path(name+".json").write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
raise SystemExit(0 if all(good.values()) else 1)
