"""Generate the stock Lean certificate for the weighted modular hexagon tree."""
import itertools
import json
from pathlib import Path
import sys

labels=('neutral','selected','rising','witness')
tags=list(itertools.product(range(4),repeat=4))
atoms=lambda t:', '.join('.'+labels[i] for i in t)
args=lambda t:' '.join('.'+labels[i] for i in t)
rowname=lambda t:'checked_' + ''.join(str(i) for i in t)

def generate(data):
    out=['''import Lean

namespace MO515077.ExposedBranch

set_option maxRecDepth 16000
set_option maxHeartbeats 0

inductive Label where
  | neutral | selected | rising | witness
  deriving DecidableEq, BEq

def height : Label → Nat
  | .neutral | .selected => 0
  | .rising => 1
  | .witness => 2

def selected (a : Label) : Bool := a == .selected

def star (a b c d : Label) : Option Int :=
  let h := height a
  let hi := max (height b) (max (height c) (height d))
  let lo := min (height b) (min (height c) (height d))
  if hi > h+1 ∨ h > lo+1 ∨ (h=1 ∧ hi≠2) then none
  else
    let covered : Bool := selected a || selected b || selected c || selected d
    let reward : Int := if selected a then (if hi=1 then 7 else 5) else 0
    some ((if covered then (4:Int) else 0)-reward)

def potential : Label → Label → Label → Label → Option Int''']
    for t,v in zip(tags,data['potential'],strict=True):
        if v is not None: out.append(f'  | {atoms(t)} => some ({v}:Int)')
    out+=['  | _, _, _, _ => none','''
def transition (a b x y c d e f : Label) : Bool :=
  match star a b x f, star b a y c, potential c d b e, potential e f d a with
  | some w, some v, some l, some r =>
    match potential a b x y with
    | some bound => decide (bound ≤ w+v+l+r)
    | none => false
  | _, _, _, _ => true

def allFour (p : Label → Bool) : Bool :=
  p .neutral && p .selected && p .rising && p .witness

theorem atLabel {p : Label → Bool} (h : allFour p = true) (i : Label) : p i = true := by
  cases i <;> simp_all [allFour]

def checkRow (a b x y : Label) : Bool :=
  allFour (fun c => allFour (fun d => allFour (fun e => allFour
    (fun f => transition a b x y c d e f))))

-- Each independent closed declaration checks all 256 local completions by kernel reduction.''']
    for t in tags:
        out.append(f'private theorem {rowname(t)} : checkRow {args(t)} = true := by decide')
    out.append('\ntheorem allRows (a b x y : Label) : checkRow a b x y = true :=\n  match a,b,x,y with')
    for t in tags: out.append(f'  | {atoms(t)} => {rowname(t)}')
    out+=['''
theorem localTransition (a b x y c d e f : Label) : transition a b x y c d e f = true := by
  have h := allRows a b x y
  unfold checkRow at h
  exact atLabel (atLabel (atLabel (atLabel h c) d) e) f

def boundaryCost (x y : Label) : Int :=
  (if selected x then 4 else 0) + (if selected y then 4 else 0)

inductive Branch : Label → Label → Label → Label → Int → Prop where
  | empty (x y : Label) (hx : x ≠ .witness) (hy : y ≠ .witness) :
    Branch .neutral .neutral x y (boundaryCost x y)
  | join (a b x y c d e f : Label) (w v l r : Int)
    (sw : star a b x f = some w) (sv : star b a y c = some v)
    (left : Branch c d b e l) (right : Branch e f d a r) :
    Branch a b x y (w+v+l+r)

theorem branchBound {a b x y : Label} {cost : Int} (tree : Branch a b x y cost) :
    ∃ t, potential a b x y = some t ∧ t ≤ cost := by
  induction tree with
  | empty x y hx hy =>
    refine ⟨boundaryCost x y, ?_, by omega⟩
    cases x <;> cases y <;> first | rfl | exact (hx rfl).elim | exact (hy rfl).elim
  | join a b x y c d e f w v l r sw sv left right ihL ihR =>
    obtain ⟨lp,hp,hl⟩ := ihL
    obtain ⟨rp,hq,hr⟩ := ihR
    have h := localTransition a b x y c d e f
    cases eq : potential a b x y with
    | none => simp [transition,sw,sv,hp,hq,eq] at h
    | some t =>
      have step : t ≤ w+v+lp+rp := by simpa [transition,sw,sv,hp,hq,eq] using h
      exact ⟨t,rfl,by omega⟩

theorem emptyExterior {cost : Int} (tree : Branch .neutral .neutral .neutral .neutral cost) :
    0 ≤ cost := by
  obtain ⟨t, ht, lower⟩ := branchBound tree
  have h : (0:Int)=t := by simpa [potential] using ht
  omega

#print axioms localTransition
#print axioms branchBound
#print axioms emptyExterior

end MO515077.ExposedBranch''']
    return '\n'.join(out)+'\n'

if __name__=='__main__':
    data=json.loads(Path(sys.argv[1]).read_text())
    Path(sys.argv[2]).write_text(generate(data))
