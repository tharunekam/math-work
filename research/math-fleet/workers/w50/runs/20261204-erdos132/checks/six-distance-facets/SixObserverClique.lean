module
prelude
public import CompactObserverWalk
public import Init.Tactics
@[expose] public section
namespace Erdos132.SmallThirteen
open Erdos132.CompactObservers (Board)

def firstCut (a b c : Nat) : Bool :=
  decide ((a=5202 ∧ b=16702 ∧ c=25642) ∨ (a=5852 ∧ b=16852 ∧ c=28772))
def noCut (_a _b _c : Nat) : Bool := false

def extendable (b : Board) (cut : Nat → Nat → Nat → Bool) (old : List Nat) (s : Nat) : Bool :=
  old.all fun a=>(decide (a<s) && (b.edge a s).isSome) &&
    old.all fun v=>!(decide (a<v) && cut a v s)

def escape (b : Board) (cut : Nat → Nat → Nat → Bool) : Nat → List Nat → Bool
  | 0,_ => false
  | k+1,old => b.stars.all fun s=>
      if extendable b cut old s then escape b cut k (old++[s]) else true

theorem descend {b : Board} {cut : Nat → Nat → Nat → Bool} {k old s}
    (green : escape b cut (k+1) old=true) (inside : s∈b.stars) (yes : extendable b cut old s=true) :
    escape b cut k (old++[s])=true := by
  have row:=List.all_eq_true.mp green s inside
  rwa [if_pos yes] at row

theorem separate (b : Board) (cut : Nat → Nat → Nat → Bool) (k : Nat)
    (next : ∀s∈b.stars,escape b cut k [s]=true) : escape b cut (k+1) []=true := by
  apply List.all_eq_true.mpr
  exact next

end Erdos132.SmallThirteen
#print axioms Erdos132.SmallThirteen.descend
#print axioms Erdos132.SmallThirteen.separate
end
