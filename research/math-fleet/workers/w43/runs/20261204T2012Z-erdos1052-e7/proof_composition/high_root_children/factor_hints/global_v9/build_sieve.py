"""Emit a universally safe proper-factor predicate from the frozen branch tables."""
import hashlib,json
from pathlib import Path
root=Path(__file__).resolve().parent
meta=json.loads((root/'comparison.json').read_text())
path=root/'compact_tables.json'
assert hashlib.sha256(path.read_bytes()).hexdigest()==meta['tables_sha256']
tables=json.loads(path.read_text())
def split(values):
    def go(lo,hi):
        if hi-lo==1:return str(values[lo])
        i=(lo+hi)//2
        return f'(if k < {i} then {go(lo,i)} else {go(i,hi)})'
    return go(0,len(values))
def fallback(entries):
    if not entries:return '1'
    if len(entries)==1:
        p,d=entries[0]
        return f'(if p == {p} then {d} else 1)'
    mid=len(entries)//2
    return f'(if p < {entries[mid][0]} then {fallback(entries[:mid])} else {fallback(entries[mid:])})'
pairs=sorted((int(p),d) for p,d in tables['fallback'].items())
first,second=tables['first'],tables['second']
data='''import Init

/-! Explicit proper factors for the frozen 99,977 completed High nodes.
True results always exhibit divisibility by a factor strictly between 1 and p.
The stored numbers are untrusted hints generated from the source-bound search. -/
set_option autoImplicit false
namespace SevenHigh.FrozenSieve

'''
data+=f'def first (k : Nat) : Nat := {split(first)}\n\ndef second (k : Nat) : Nat := {split(second)}\n\ndef fallback (p : Nat) : Nat := {fallback(pairs)}\n'
data+=f'''
def divisor (p : Nat) : Nat :=
  let g := Nat.gcd p (first (p % {len(first)}))
  if g == p then
    let h := Nat.gcd p (second (p % {len(second)}))
    if h == p then fallback p else h
  else g

def comp (p : Nat) : Bool :=
  let d := divisor p
  Nat.blt 1 d && Nat.blt d p && (p % d == 0)

end SevenHigh.FrozenSieve
#print axioms SevenHigh.FrozenSieve.comp
'''
(root/'FrozenSieve.lean').write_text(data)
proof='''import FrozenSieve
import Mathlib.Data.Nat.Prime.Basic
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
namespace SevenHigh.FrozenSieve

theorem comp_false {p : Nat} (hp : p.Prime) : comp p = false := by
  let d := divisor p
  change (Nat.blt 1 d && Nat.blt d p && (p % d == 0)) = false
  by_contra h
  rw [Bool.not_eq_false, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, beq_iff_eq] at h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with e | e <;> omega

end SevenHigh.FrozenSieve
#print axioms SevenHigh.FrozenSieve.comp_false
'''
(root/'FrozenSieveSound.lean').write_text(proof)
