#!/usr/bin/env python3
"""Freeze the exact ordered cap-3 clauses from the original archived input."""
import hashlib,json,tarfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
SHA='7d5c1d906c5c7a182821534c47fc328ffa2ba27d4eaa4f2d187df9b41cf47839'
with tarfile.open(ROOT/'c3333-catalog-review/certificate-bundle.tar.gz') as t:
    data=t.extractfile('catalog-proof.cnf').read()
assert hashlib.sha256(data).hexdigest()==SHA
lines=data.splitlines(keepends=True)
assert lines[0]==b'p cnf 2308 56519\n' and len(lines)==56520
rows=[]
for b in lines[53841:55858]:
    r=list(map(int,b.split()));assert r[-1]==0 and 0 not in r[:-1];rows.append(r[:-1])
assert len(rows)==2017
payload='import CounterCap3Review\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 20000000\n\nopen Std.Sat\n\nnamespace Packing35.CornerCounterReview\n\n/-- Original CNF rows 53841..55857, preserving signs and order. -/\ndef savedCounterClauses : List (CNF.Clause ℕ) := [\n'
payload+=',\n'.join('  ['+', '.join(f'({abs(v)}, {str(v>0).lower()})' for v in r)+']' for r in rows)
payload+='''
]

def savedCounterFormula : CNF ℕ := ⟨savedCounterClauses.toArray⟩

theorem saved_counter_length : savedCounterClauses.length = 2017 := by decide

/-- Kernel reduction compares every literal of every original numbered row. -/
theorem saved_counter_clauses :
    savedCounterClauses.toArray = ((formula orderedPrimitives).relabel varCode).clauses := by
  decide +kernel

theorem saved_counter_formula :
    savedCounterFormula = (formula orderedPrimitives).relabel varCode := by
  apply CNF.Internal.ext_iff.mpr
  exact saved_counter_clauses

theorem saved_counter_physical (a : ℕ → Bool) (H : Finset ℕ) (cap : H.card ≤ 3)
    (holes : ∀ p : Position, a (1153 + p.val) = decide (p.val ∈ H)) :
    savedCounterFormula.eval (extend a H) = true := by
  rw [saved_counter_formula]
  exact dimacs_formula_extends a H cap holes

theorem saved_counter_extends (a : ℕ → Bool) (H : Finset ℕ) (cap : H.card ≤ 3)
    (holes : ∀ p : Position, a (1153 + p.val) = decide (p.val ∈ H)) :
    ∃ b : ℕ → Bool,
      (∀ v, v < 1442 ∨ 2308 < v → b v = a v) ∧
      savedCounterFormula.eval b = true := by
  exact ⟨extend a H, extend_outside a H, saved_counter_physical a H cap holes⟩

#print axioms saved_counter_length
#print axioms saved_counter_clauses
#print axioms saved_counter_formula
#print axioms saved_counter_physical
#print axioms saved_counter_extends

end Packing35.CornerCounterReview
'''
folder=ROOT/'c3333-corner-lean-v1';out=folder/'CounterCap3SavedReview.lean';out.write_text(payload)
(folder/'SAVED-SOURCE.json').write_text(json.dumps(dict(kind='literal_counter_slice_extraction',source='c3333-catalog-review/certificate-bundle.tar.gz:catalog-proof.cnf',cnf_sha256=SHA,one_based_rows=[53841,55857],rows=2017,slice_sha256=hashlib.sha256(b''.join(lines[53841:55858])).hexdigest(),lean_source=out.name,lean_sha256=hashlib.sha256(payload.encode()).hexdigest(),kernel_checked=False),indent=2)+'\n')
print(json.dumps({'file':str(out),'bytes':len(payload.encode()),'sha256':hashlib.sha256(payload.encode()).hexdigest()}))
