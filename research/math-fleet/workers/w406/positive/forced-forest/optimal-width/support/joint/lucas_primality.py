"""Generate the full primality implication from the W406 Lucas certificate API."""
from pathlib import Path
import hashlib
import json

here=Path(__file__).resolve().parent
data=json.loads((here/'prime-certificates.json').read_text())
rows=data['certificates']
target=data['targets']
seen=set()
def linked(proofs):
    return ''.join('⟨'+p+', ' for p in proofs)+'True.intro'+'⟩'*len(proofs)
lines=['import MathFleet.W406.PrimeCertificates','','/- Primality proofs for the retained prime entries. TheBarLab supplied the recurrence;',
       'W114 supplied the original modular arithmetic and certificate data. -/',
       'namespace MathFleet.W406.RetainedPrimeCertificates','open MathFleet.W406.PrimeCertificates',
       'set_option maxRecDepth 65536','set_option maxHeartbeats 15000000','',
       'private theorem p2 : Nat.Prime 2 := Nat.prime_two','']
for n,w,fs in rows:
    if n==2:
        assert (w,fs)==(1,[]);seen.add(2);continue
    assert all(p in seen for p in fs)
    lines += [f'private theorem p{n} : Nat.Prime {n} :=',f'  certify {n} {w} [{",".join(map(str,fs))}]',
              '    '+linked([f'p{p}' for p in fs]),'    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)','']
    seen.add(n)
assert len(target)==395 and all(v in seen for v in target)
lines += ['def retained : List Nat := ['+','.join(map(str,target))+']','',
          'theorem all_prime : PrimeList retained :=','  '+linked([f'p{p}' for p in target]),'',
          'theorem prime_of_mem {q : Nat} (hq : q ∈ retained) : Nat.Prime q := by',
          '  have member : ∀ xs : List Nat, PrimeList xs → ∀ p ∈ xs, Nat.Prime p := by',
          '    intro xs','    induction xs with','    | nil => simp',
          '    | cons h t ih =>','      intro ok p hp','      rcases List.mem_cons.mp hp with eq | rest',
          '      · subst p','        exact ok.1','      · exact ih ok.2 p rest','  exact member retained all_prime q hq',
          '','#print axioms prime_of_mem','end MathFleet.W406.RetainedPrimeCertificates','']
raw='\n'.join(lines).encode();(here/'RetainedPrimeCertificates.lean').write_bytes(raw)
print(len(seen),len(target),len(raw),hashlib.sha256(raw).hexdigest())
