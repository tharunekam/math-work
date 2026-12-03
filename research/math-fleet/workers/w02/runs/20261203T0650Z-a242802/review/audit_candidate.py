"""Compile a byte-pinned submission with named and independently expanded target guards."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from datetime import datetime, timezone

source = Path(sys.argv[1]).resolve()
expected = sys.argv[2]
out = Path(__file__).resolve().parent
data = source.read_bytes()
actual = hashlib.sha256(data).hexdigest()
if actual != expected:
    raise ValueError(f"Candidate changed: {actual} != {expected}")
guard = """
example : _root_.OMA.R_oeis_a242802_R1.H1 := _root_.OMA.solution

example : ∀ n : ℕ, 3 < n → n ≤ 3000 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ 1 ≤ n-p ∧
      ∃ q : ℕ, q.Prime ∧ q < _root_.Nat.nth _root_.Nat.Prime (n-p-1) ∧
        ((n-p)*q) % (_root_.Nat.nth _root_.Nat.Prime (n-p-1)) = 1 :=
  _root_.OMA.solution

#print axioms _root_.OMA.solution
""".encode("utf-8")
driver = out / "ReviewedCandidate.lean"
driver.write_bytes(data + b"\n" + guard)
run = subprocess.run(["lake", "env", "lean", str(driver)], cwd=os.environ["OMA_FC"],
                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
log = run.stdout.decode()
(out / "independent-kernel.log").write_text(log)
match = re.search(r"'OMA.solution' depends on axioms:\s*\[([^\]]*)\]",log)
axioms = sorted(x.strip() for x in match.group(1).split(",") if x.strip()) if match else None
ok = run.returncode == 0 and axioms is not None and set(axioms) <= {"propext","Classical.choice","Quot.sound"}
result = {"target":"oeis-a242802.R1.H1","stage":"independent_kernel_review",
          "proof_sha256":actual,"proof_bytes":len(data),"driver_sha256":hashlib.sha256(driver.read_bytes()).hexdigest(),
          "guards":["_root_.OMA.R_oeis_a242802_R1.H1","expanded membership with zero-indexed Nat.nth"],
          "exit_code":run.returncode,"axioms":axioms,"status":"pass" if ok else "fail",
          "checked_at":datetime.now(timezone.utc).isoformat()}
(out / "independent-kernel.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps(result));sys.exit(0 if ok else 1)
