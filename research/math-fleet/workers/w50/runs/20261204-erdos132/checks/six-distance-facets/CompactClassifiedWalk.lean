module
prelude
public import CompactObserverWalk
public import Init.Tactics
@[expose] public section
noncomputable section
namespace Erdos132.CompactObservers
def clear (denied : Nat → Nat → Nat → Bool) (old : List Nat) (s : Nat) :=
  old.all fun a=>old.all fun b=>!(decide (a<b) && denied a b s)

def grade (b : Board) (denied : Nat → Nat → Nat → Bool) (goal : List Nat → Bool) : Nat → List Nat → List Nat → Bool
  | 0,_,mass => goal mass
  | k+1,old,mass => b.stars.all fun s=>
      if old.all (fun a=>decide (a<s)) && clear denied old s then
        match attachments b s old with
        | none => true
        | some hs => grade b denied goal k (old++[s]) (mass++rays s++hs)
      else true

inductive Witness (b : Board) (denied : Nat → Nat → Nat → Bool) : Nat → List Nat → List Nat → List Nat → Prop where
  | stop (old mass) : Witness b denied 0 old mass mass
  | step {k old mass last s hs} (present : s∈b.stars)
      (asc : old.all (fun a=>decide (a<s))=true)
      (cuts : clear denied old s=true)
      (joined : attachments b s old=some hs)
      (next : Witness b denied k (old++[s]) (mass++rays s++hs) last) :
      Witness b denied (k+1) old mass last

theorem classified {b : Board} {denied : Nat → Nat → Nat → Bool} {test : List Nat → Bool} {k old mass final}
    (path : Witness b denied k old mass final) (green : grade b denied test k old mass=true) :
    test final=true := by
  induction path with
  | stop => exact green
  | step present asc cuts joined child ih =>
    have row:=List.all_eq_true.mp green _ present
    rw [asc,cuts] at row
    change (match attachments _ _ _ with | none => true | some hs => grade _ _ _ _ _ (_++rays _++hs))=true at row
    rw [joined] at row
    exact ih row

theorem divide (b : Board) (denied : Nat → Nat → Nat → Bool) (test : List Nat → Bool) (k : Nat)
    (all : ∀s∈b.stars,grade b denied test k [s] (b.base++rays s)=true) :
    grade b denied test (k+1) [] b.base=true := by
  apply List.all_eq_true.mpr
  intro s mem
  change grade b denied test k [s] (b.base++rays s++[])=true
  rw [List.append_nil]
  exact all s mem

def profile (hues expected : List Nat) : Bool :=
  let f:=(List.range 5).map (fun c=>hues.count c)
  expected.all (fun m=>decide (f.count m=expected.count m))

def elevenProfile (hues : List Nat) : Bool :=
  profile hues [2,9,10,13,21] || profile hues [3,10,10,12,20] || profile hues [3,10,12,12,18]

def twelveProfile (hues : List Nat) : Bool := profile hues [3,12,12,15,24]
end Erdos132.CompactObservers
#print axioms Erdos132.CompactObservers.classified
#print axioms Erdos132.CompactObservers.divide
end
