"""Bind the physical first 64 retained deductions to named semantic clauses of the 204-cell model."""
from pathlib import Path
import json
ids=json.loads(Path('Pilot64.json').read_text())['base_dimacs_original_one_based']
ledger=[]
n=204
for d in range(1,n):
 for a in range(n):
  if a+2*d<n:ledger.append(f'redClause {a} {d} (by decide) (by decide)')
for d in range(1,n):
 for a in range(n):
  if a+16*d<n:ledger.append(f'blueClause {a} {d} (by decide) (by decide)')
for i in range(n+1):
 ledger.append(f'zeroClause {i}')
 for k in range(17):
  if i<k+1:ledger.append(f'rangeClause {i} {k+1} (by decide) (by decide)')
  ledger.append(f'monotoneClause {i} {k} (by decide)')
for i in range(n):
 for k in range(17):
  for j in range(4):ledger.append(f'((changes {i} ⟨{k},by decide⟩)[{j}]?.getD (zeroClause 0))')
ledger.append('capClause')
for s in range(n-16):
 for k in range(17):ledger.append(f'rowCountClause {s} {k} (by decide) (by decide)')
assert len(ledger)==32414
txt='''import Pilot64
import Formula204

namespace Green17PrefixPilot
open Green17Prefix204
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def source : Array CheckedClause := #[
'''+',\n'.join('  '+ledger[i-1] for i in ids)+''']

def sourceAt (i : Nat) : CheckedClause := source[i]?.getD (zeroClause 0)

theorem consistent : (List.range '''+str(len(ids))+''').all (fun i => lookup i == (sourceAt i).clause) = true := by decide +kernel

theorem from_original (f : Nat → Bool) (model : LocalModel f) :
    ∀ i, i<'''+str(len(ids)+64)+''' → (lookup i).eval (assignment f) = true := by
  apply derived (assignment f)
  intro i hi
  have eqn := List.all_eq_true.mp consistent i (List.mem_range.mpr hi)
  have same : lookup i = (sourceAt i).clause := beq_iff_eq.mp eqn
  rw [same]
  exact (sourceAt i).sound f model

#print axioms consistent
#print axioms from_original
end Green17PrefixPilot
'''
Path('PilotModel.lean').write_text(txt)
