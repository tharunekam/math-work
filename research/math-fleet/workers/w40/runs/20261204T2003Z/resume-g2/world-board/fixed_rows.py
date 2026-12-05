"""Specialize the proof of unit propagation for each of the four original clause arities."""
from pathlib import Path
import sys
dest=Path(sys.argv[1])
s='''import Common
namespace W40FixedRows
open W40PackedBoard

def addWhen (go : Bool) (b : Board) (l : Lit) (xs : Nat) := if go then put b l xs else b

theorem addWhen_good (go : Bool) {v : Nat → Bool} {r : Nat} {b : Board} {l : Lit} {xs : Nat}
    (hg : Good v r b) (forced : xs.testBit r = true → v l.1 = l.2) : Good v r (addWhen go b l xs) := by
  cases go with
  | false => exact hg
  | true => exact put_good hg forced

theorem false_col {v : Nat → Bool} {r : Nat} {b : Board} (hg : Good v r b) (x : Lit)
    (bit : (col b (neg x)).testBit r = true) : v x.1 ≠ x.2 := by
  have no := hg (neg x) bit
  change v x.1 = !x.2 at no
  intro yes
  rw [yes] at no
  exact Bool.noConfusion (by simpa using no : false = true)
'''
# A direct truth-table contradiction avoids any assumptions on the underlying valuation.
s=s[:s.index('  exact Bool.noConfusion')]+'''  cases x.2 <;> simp_all
'''
letters='xyzw'
for arity in range(1,5):
    names=list(letters[:arity]);xs=' '.join(names)
    mask='mask' if arity==1 else '_mask'
    s+=f'\ndef row{arity} (snap : Board) ({mask} directions : Nat) ({xs} : Lit) : Board :=\n'
    if arity>1:
        for x in names:s+=f'  let f{x} := col snap (neg {x})\n'
    for pos,x in enumerate(names):
        n=' &&& '.join('f'+y for y in names if y!=x) if arity>1 else 'mask'
        prev='snap' if not pos else 'r'+str(pos)
        s+=f'  let r{pos+1} := addWhen (directions.testBit {pos}) {prev} {x} ({n})\n'
    s+=f'  r{arity}\n\n'
    s+=f'theorem good{arity} {{v : Nat → Bool}} {{r : Nat}} (b : Board) (m dir : Nat) ({xs} : Lit)\n    (hg : Good v r b) (hc : modelsClause v [{",".join(names)}]) : Good v r (row{arity} b m dir {xs}) := by\n'
    s+=f'  unfold row{arity}\n  dsimp only\n'
    s+='  obtain ⟨lit,member,truth⟩ := hc\n  simp only [List.mem_cons,List.not_mem_nil,or_false] at member\n'
    for pos in range(arity-1,-1,-1):
        x=names[pos];others=[y for y in names if y!=x]
        s+='  apply addWhen_good\n  case forced =>\n    intro bit\n'
        if len(others)>1:s+='    simp only [Nat.testBit_and,Bool.and_eq_true] at bit\n'
        if len(others)==2:bits=['bit.1','bit.2']
        elif len(others)==3:bits=['bit.1.1','bit.1.2','bit.2']
        else:bits=['bit']
        if arity==1:s+='    simpa only [member] using truth\n'
        else:
            s+='    rcases member with '+' | '.join(['rfl']*arity)+'\n'
            for y in names:
                s+=('    · exact truth\n' if y==x else f'    · exact False.elim ((false_col hg lit {bits[others.index(y)]}) truth)\n')
    s+='  exact hg\n'
s+='\ndef runRow (b : Board) (m d : Nat) : List Lit → Board\n'
for k in range(1,5):
 ns=list(letters[:k]);s+='  | ['+','.join(ns)+'] => row'+str(k)+' b m d '+' '.join(ns)+'\n'
s+='  | _ => b\n\n'
s+='''theorem runRow_good {v : Nat → Bool} {r : Nat} (b : Board) (mask dir : Nat) (rs : List Lit)
    (good : Good v r b) (modeled : modelsClause v rs) : Good v r (runRow b mask dir rs) := by
  unfold runRow
  split
'''
for k in range(1,5):s+='  next => exact good'+str(k)+' b mask dir '+' '.join('_' for _ in range(k))+' good modeled\n'
s+='  next => exact good\nend W40FixedRows\n#print axioms W40FixedRows.runRow_good\n'
dest.write_text(s)
