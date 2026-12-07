"""Emit closed Lean obligations for the archived W406 Lucas certificates."""
from pathlib import Path
import hashlib
import json
import subprocess

here = Path(__file__).resolve().parent
source = here / 'prime-certificates.json'
if not source.is_file():
    source = here / 'joint/prime-certificates.json'
data = json.loads(source.read_bytes())
rows = data['certificates']
assert rows[0] == [2, 1, []] and len(rows) == 1046
assert len(data['targets']) == 395
positions = {n: i for i, (n, _, _) in enumerate(rows)}
assert all(positions[f] < positions[n] for n, _, factors in rows for f in factors)
assert all(n in positions for n in data['targets'])
start = """import Init

/- Arithmetic premises of the Lucas certificates for 395 prime entries used in the
finite prime-43 certificate. Modular exponentiation is the base-256 definition
from W406 PrimeCertificates, adapted from W114's zero-three checker. -/
namespace MathFleet.W406.LucasScalars

def modPow (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % n
  | f+1, a, e =>
    if e=0 then 1 % n
    else ((modPow n f a (e/256))^256 * a^(e%256)) % n

structure Entry where
  n : Nat
  witness : Nat
  factors : List Nat

def checks (r : Entry) : Bool :=
  let n := r.n
  decide (r.factors.prod = n-1) &&
    decide (n-1 < 256^16) &&
    decide (modPow n 16 r.witness (n-1) = 1%n) &&
    r.factors.all (fun p => decide (modPow n 16 r.witness ((n-1)/p) ≠ 1%n))

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
"""
size = 16
parts = []
labels = []
for i in range(1,len(rows),size):
    part = rows[i:i+size]
    idx = len(labels)
    literals = ',\n  '.join(f'⟨{n},{a},[{",".join(map(str,fs))}]⟩' for n,a,fs in part)
    parts.append(f'private def rows{idx} : List Entry := [\n  {literals}]')
    parts.append(f'private theorem good{idx} : rows{idx}.all checks = true := by decide +kernel')
    labels.append(f'good{idx}')
mid='\n\n'.join(parts)
def comb(names):
    if len(names)==1:return names[0]
    m=len(names)//2
    return f'⟨{comb(names[:m])}, {comb(names[m:])}⟩'
def goal(ns):
    if len(ns)==1:return ns[0].replace('good','rows')+'.all checks = true'
    m=len(ns)//2
    return f'({goal(ns[:m])} ∧ {goal(ns[m:])})'
body=start+'\n'+mid+f'\n\ntheorem all_correct : {goal(labels)} :=\n  {comb(labels)}\n\n#print axioms all_correct\nend MathFleet.W406.LucasScalars\n'
out=here/'LucasScalars.lean'
out.write_text(body)
print(len(rows)-1,len(data['targets']),len(labels),len(body.encode()),hashlib.sha256(body.encode()).hexdigest())
