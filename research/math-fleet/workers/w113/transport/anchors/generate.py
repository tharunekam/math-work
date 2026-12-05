"""Generate decidable integer bounds for every dated original N3 point."""
import hashlib
import json
import lzma
import sys
from pathlib import Path
from fractions import Fraction

ROOT = Path(__file__).resolve().parent
POINTS_SHA = '47a85edc3a162204b5e08528f50574978fdbde3fe1dd0a42c4713cea7417676a'
raw = (ROOT / 'points.xz').read_bytes()
assert hashlib.sha256(raw).hexdigest() == POINTS_SHA
cases = json.loads(lzma.decompress(raw))['cases']
edges = [(0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(0,8),(1,5),(1,8),(2,6),(2,9),(3,6),(3,9),(4,7),(4,10),(5,6),(6,7),(7,8),(8,9),(9,10),(5,10),(5,11),(7,11),(9,11),(11,12),(6,12),(8,12),(10,12)]
assert len({tuple(sorted(e)) for e in edges}) == 28
rows, witnesses, seen = [], [], set()
for line in (ROOT / 'endpoints.tsv').read_text().splitlines():
    path, _, _, energy, mask, pivot = line.split()
    energy, mask, pivot = map(int, (energy, mask, pivot))
    assert path not in seen
    seen.add(path)
    cap = [2*x for x in cases[path]['point']]
    d = sum(cap)
    y = [c if mask >> i & 1 else 0 for i, c in enumerate(cap)]
    if pivot < 13:
        assert not mask >> pivot & 1
        y[pivot] = d//2 - sum(y)
    assert 2*sum(y) == d and all(0 <= a <= b for a,b in zip(y,cap))
    assert energy == 2*sum(y[i]*y[j] for i,j in edges)
    assert energy*121 <= 4*d*d
    rows.append(f'⟨{d}, #{cap}, #{y}⟩')
    witnesses.append(Fraction(energy,d*d))
assert set(cases) == seen and len(rows) == 1776
header = """import Std

namespace N3Anchor
set_option maxRecDepth 10000
set_option maxHeartbeats 0

structure Anchor where
  denominator : Nat
  center : Array Nat
  numerator : Array Nat

def coord (x : Array Nat) (i : Nat) : Nat := (x[i]?).getD 0
"""
mass = ' + '.join(f'coord x {i}' for i in range(13))
cost = ' + '.join(f'coord x {i} * coord x {j}' for i,j in edges)
header += f'\ndef mass (x : Array Nat) : Nat := {mass}\n'
header += f'\ndef orderedCost (x : Array Nat) : Nat := 2 * ({cost})\n'
header += """
def valid (a : Anchor) : Bool :=
  a.denominator > 0 && a.center.size == 13 && a.numerator.size == 13 &&
  mass a.center == a.denominator && 2 * mass a.numerator == a.denominator &&
  (List.range 13).all (fun i => coord a.numerator i ≤ coord a.center i) &&
  121 * orderedCost a.numerator ≤ 4 * a.denominator ^ 2

"""
groups = []
for start in range(0,len(rows),16):
    name = f'group{start//16:03}'
    groups.append(name)
    header += f'def {name} : List Anchor := [\n  '+',\n  '.join(rows[start:start+16])+']\n'
    header += f'theorem {name}_valid : {name}.all valid = true := by decide +kernel\n\n'
header += 'def groups : List (List Anchor) := ['+', '.join(groups)+']\n'
header += 'theorem all_valid : groups.all (fun g => g.all valid) = true := by\n'
header += '  simp only [groups, List.all_cons, List.all_nil, Bool.true_and, '+', '.join(n+'_valid' for n in groups)+']\n'
header += """
theorem valid_of_mem {g : List Anchor} (hg : g ∈ groups) {a : Anchor} (ha : a ∈ g) :
    valid a = true :=
  List.all_eq_true.mp (List.all_eq_true.mp all_valid g hg) a ha

end N3Anchor

#print axioms N3Anchor.valid_of_mem
"""
(ROOT / 'H1N3AnchorNumbers.lean').write_text(header)
print(json.dumps(dict(anchors=len(rows), groups=len(groups), edges=len(edges), min_cost=str(min(witnesses)), max_cost=str(max(witnesses)), max_radius='42/3025', file_sha256=hashlib.sha256(header.encode()).hexdigest()), indent=2))
