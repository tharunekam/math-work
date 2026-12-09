module
prelude
public import Init.Data.List.BasicAux
public import Init.Data.List.Lemmas
public import Init.Data.List.Nat.Range
public import Init.Data.List.Count
public import Init.Tactics
@[expose] public section
noncomputable section
namespace Erdos132.CompactObservers

structure Board where
  base : List Nat
  stars : List Nat
  edge : Nat → Nat → Option Nat

def rays (s : Nat) := (List.range 7).map (fun i=>s/5^i%5)

def attachments (b : Board) (s : Nat) : List Nat → Option (List Nat)
  | [] => some []
  | a::xs => do
      let h ← b.edge a s
      let rest ← attachments b s xs
      return h::rest

def rare (n : Nat) (hues : List Nat) : Bool :=
  decide (2≤((List.range 5).filter (fun c=>decide (0<hues.count c ∧ hues.count c≤n))).length)

/-- After each new observer, count its seven pin distances and then
its joins to the earlier observers. Every original pin-to-pin edge is
already present in the initial list. -/
def walk (b : Board) (goal : List Nat → Bool) : Nat → List Nat → List Nat → Bool
  | 0,_,mass => goal mass
  | k+1,old,mass => b.stars.all fun s=>
      if old.all (fun a=>decide (a<s)) then
        match attachments b s old with
        | none => true
        | some hs => walk b goal k (old++[s]) (mass++rays s++hs)
      else true

inductive Observed (b : Board) : Nat → List Nat → List Nat → List Nat → Prop where
  | stop (old mass) : Observed b 0 old mass mass
  | step {k old mass last s hs} (present : s∈b.stars)
      (asc : old.all (fun a=>decide (a<s))=true)
      (joined : attachments b s old=some hs)
      (next : Observed b k (old++[s]) (mass++rays s++hs) last) :
      Observed b (k+1) old mass last

theorem result_of_observed {b : Board} {test : List Nat → Bool} {k old mass final}
    (path : Observed b k old mass final) (green : walk b test k old mass=true) :
    test final=true := by
  induction path with
  | stop => exact green
  | step present asc joined child ih =>
    have row:=List.all_eq_true.mp green _ present
    rw [if_pos asc,joined] at row
    exact ih row
end Erdos132.CompactObservers
#print axioms Erdos132.CompactObservers.result_of_observed
end
