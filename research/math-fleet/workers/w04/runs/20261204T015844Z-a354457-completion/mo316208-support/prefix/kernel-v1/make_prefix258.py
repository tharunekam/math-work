"""Build the exact finite-prefix Lean source from authenticated old/new paths."""
import ast
import hashlib
import json
import pathlib
import re

root = pathlib.Path(__file__).resolve().parent
old = root / "input/Prefix128.lean"
assert hashlib.sha256(old.read_bytes()).hexdigest() == "595a71b6f2f2959dece288fd06b897e6ef169430195734240ddfd82e14f0b79b"
text = old.read_text()
section = text.split("noncomputable def prefixPaths : List (List Nat) :=", 1)[1].split("noncomputable def prefixSeed", 1)[0]
paths = ast.literal_eval(section.strip())
assert len(paths) == 121
for n in range(129, 258):
    record = json.loads((root / f"witnesses129-257/n{n}.json").read_text())
    assert record["n"] == n
    paths.append(record["path"])
assert len(paths) == 250
for n, path in enumerate(paths, 8):
    assert sorted(path) == list(range(1, n + 1))

header = '''import Lean

/-!
# Finite prefix for Sun's permutation conjecture

Source: https://mathoverflow.net/questions/316208.
The n=8..128 paths are reused unchanged from w09's archived Prefix128.lean.
The n=129..257 paths use the integer-weight graph search of w09 and @romius,
adapted here to unrestricted endpoints, with independent exact arithmetic replay.
The arithmetic definition below is the registered target's adjSum, with Nat/Rat
written explicitly. This file proves only the finite prefix through 257.
-/

namespace MO316208Prefix258

set_option maxRecDepth 131072
set_option maxHeartbeats 200000000

def adjSum (l : List Nat) : Rat :=
  (List.zipWith (fun x y : Nat => 1 / ((x : Rat) ^ 2 - (y : Rat) ^ 2)) l l.tail).sum

noncomputable def paths : List (List Nat) := [
'''
body = ",\n".join("  [" + ",".join(map(str, a)) + "]" for a in paths)
tail = ''']

noncomputable def seed (n : Nat) : List Nat := paths[n-8]?.getD []

noncomputable def prefixCheck : Bool :=
  (List.range 258).all fun n => if 7<n then
    decide ((seed n).Perm (List.range' 1 n) ∧ adjSum (seed n)=0) else true

theorem prefix_check : prefixCheck=true := by decide +kernel

theorem finite_8_257 (n : Nat) (lo : 7<n) (hi : n≤257) :
    ∃ l : List Nat, l.Perm (List.range' 1 n) ∧ adjSum l=0 := by
  have h := List.all_eq_true.mp prefix_check n (List.mem_range.mpr (by omega))
  rw [if_pos lo] at h
  exact ⟨seed n, of_decide_eq_true h⟩

#print axioms prefix_check
#print axioms finite_8_257

end MO316208Prefix258
'''
out = root / "Prefix258.lean"
out.write_text(header + body + "\n" + tail)
manifest = {
    "path_count": len(paths), "interval": [8, 257],
    "source_sha256": hashlib.sha256(out.read_bytes()).hexdigest(),
    "old_prefix_sha256": hashlib.sha256(old.read_bytes()).hexdigest(),
    "generator_sha256": hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
    "all_n_proof": False, "lean_check_pending": True,
}
(root / "prefix258-source.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(json.dumps(manifest))
