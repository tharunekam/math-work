"""Emit a portable Lean certificate for every edge of the width-ten graph."""
from functools import cache
from pathlib import Path
import sys
from verify_critical_graph import N, phi, equal, core, cycle, reach_core, outside_edges

def level(u):
    if u in core:
        return 17
    if reach_core(u) >= 0:
        return max(17+reach_core(u), outside_edges(u))
    return outside_edges(u)
height=[level(u) for u in range(N)]
phase=[0]*N
for u in core:
    rows={r for v,r in equal[u] if v in core}
    assert len(rows)==1
    phase[u]=cycle.index(rows.pop())
for u in range(N):
    assert 0<=height[u]<=24
    assert (height[u]==17)==(u in core)
    for v,r in equal[u]:
        assert height[v]<height[u] or (height[v]==height[u]==17 and
               r==cycle[phase[u]] and phase[v]==(phase[u]+1)%7)

out=Path(sys.argv[1] if len(sys.argv)>1 else '.')
out.mkdir(parents=True,exist_ok=True)
def array(seq):
    return '#[' + ','.join(map(str,seq)) + ']'
s = '''import Init

namespace Rule30Critical

def bit (b : Bool) : Nat := if b then 1 else 0
def row (s : Nat) (a : Bool) := bit a + 2*(s%8)
def next (s : Nat) (a b : Bool) : Nat :=
  let z := bit a + 2*s + 2048*bit b
  (z ^^^ ((z >>> 1) ||| (z >>> 2)))%1024
def white (r : Nat) (i : Nat) := if r.testBit i then 0 else 1
def mass (r : Nat) := white r 0 + white r 1 + white r 2 + white r 3

'''
for name,arr,bits in [('potential',phi,4),('rank',height,5),('phase',phase,3),('rowCode',cycle,4)]:
    assert max(arr) < (1 << bits)
    packed=sum(value << (bits*i) for i,value in enumerate(arr))
    assert all(((packed >> (bits*i)) % (1 << bits)) == value for i,value in enumerate(arr))
    s+='def '+name+' (i : Nat) : Nat := (0x'+format(packed,'x')+' >>> ('+str(bits)+'*i))%'+str(1 << bits)+'\n'
s+='''
def valid (s : Nat) (l r : Bool) : Prop :=
  let v := next s l r
  let m := mass (row s l)
  potential s ≤ 15 ∧ rank s ≤ 24 ∧ phase s < 7 ∧
  potential v + 11 ≤ potential s + 7*m ∧
  (potential v + 11 = potential s + 7*m →
    rank v < rank s ∨ (rank s=17 ∧ rank v=17 ∧
       row s l = rowCode (phase s) ∧ phase v=(phase s+1)%7))

instance decidableValid (s : Nat) (l r : Bool) : Decidable (valid s l r) := by
  unfold valid
  infer_instance

def good (s : Nat) : Bool :=
  (decide (valid s false false) && decide (valid s false true)) &&
    (decide (valid s true false) && decide (valid s true true))

def block (lo : Nat) : Nat → Bool
  | 0 => true
  | n+1 => block lo n && good (lo+n)

theorem of_block (lo n : Nat) (h : block lo n=true) (s : Nat) (ha : lo≤s) (hb : s<lo+n) :
    good s=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [block,Bool.and_eq_true] at h
    by_cases he : s=lo+n
    · simpa only [he] using h.2
    · exact ih h.1 (by omega)

def Region (lo hi : Nat) := ∀s, lo≤s → s<hi → good s=true

theorem joined {a b c : Nat} (x : Region a b) (y : Region b c) : Region a c := by
  intro s ha hc
  by_cases hb : s<b
  · exact x s ha hb
  · exact y s (by omega) hc

end Rule30Critical
#print axioms Rule30Critical.of_block
#print axioms Rule30Critical.joined
'''
(out/'CriticalCore.lean').write_text(s)
# Small independent kernel reductions keep the proof replay resumable.
for g in range(8):
    text='import CriticalCore\nnamespace Rule30Critical\n'
    items=[]
    for j in range(8):
        lo=128*g+16*j
        name='chunk'+str(lo)
        text+=f'set_option maxRecDepth 8192 in\nset_option maxHeartbeats 4500000 in\nprivate theorem {name} : Region {lo} {lo+16} := of_block {lo} 16 (by decide)\n'
        items.append(name)
    def combine(names):
        if len(names)==1: return names[0]
        k=len(names)//2
        return '(joined '+combine(names[:k])+' '+combine(names[k:])+')'
    text+=f'theorem group{g} : Region {128*g} {128*g+128} := '+combine(items)+'\nend Rule30Critical\n'
    text+=f'#print axioms Rule30Critical.group{g}\n'
    (out/f'CriticalGroup{g}.lean').write_text(text)
s=''.join(f'import CriticalGroup{g}\n' for g in range(8))+'namespace Rule30Critical\n'
s+='theorem full : Region 0 1024 := '+combine([f'group{g}' for g in range(8)])+'\n'
s+='''
theorem certificate (s : Nat) (hs : s<1024) (l r : Bool) : valid s l r := by
  have h := full s (Nat.zero_le _) hs
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  cases l <;> cases r
  · exact h.1.1
  · exact h.1.2
  · exact h.2.1
  · exact h.2.2

end Rule30Critical
#print axioms Rule30Critical.full
#print axioms Rule30Critical.certificate
'''
(out/'CriticalFinal.lean').write_text(s)
