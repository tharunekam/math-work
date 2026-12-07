import FieldSpoke

namespace Erdos132.FieldSpoke.AnchorCover
open Erdos132.FourCoefficient

def isClosed (m : Modulus) (v : V) : Bool :=
  match m with
  | .linear _ => decide (v.b=0 ∧ v.c=0 ∧ v.d=0)
  | .quadratic _ _ => decide (v.c=0 ∧ v.d=0)
  | .cubic _ _ _ => decide (v.d=0)
  | .quartic _ _ _ _ => true

theorem closed_of_true {m : Modulus} {v : V} (h : isClosed m v=true) : Closed m v := by
  cases m <;> simpa [isClosed,Closed] using h

def avoids (r : Model) (i j : Nat) (t : Triple) : Bool :=
  let (a,b,c) := t
  decide (a<b ∧ b<c ∧ c<r.n ∧ a≠i ∧ b≠i ∧ c≠i ∧ a≠j ∧ b≠j ∧ c≠j ∧
    (frame r a b c).G≠zero)

def marked (special : Option (Nat × Nat)) (i j : Nat) : Bool :=
  decide (special=some (min i j,max i j))

/-- Data of the one six-site row whose four unmarked neighbours are collinear. -/
abbrev SpecialShape (r : Model) : Prop :=
  r.n=6 ∧ r.palette=[constant 9,constant 3,constant 1,constant 4] ∧
  edge r 0 4=constant 1 ∧ edge r 0 5=constant 4 ∧ edge r 4 5=constant 1 ∧
  edge r 4 1=constant 4 ∧ edge r 5 1=constant 1 ∧
  edge r 0 2=constant 3 ∧ edge r 0 3=constant 3 ∧
  edge r 1 2=constant 3 ∧ edge r 1 3=constant 3

def binding (r : Model) (special : Option (Nat × Nat)) : Bool :=
  decide (special=none ∨ (special=some (2,3) ∧ SpecialShape r))

def check (r : Model) (special : Option (Nat × Nat)) : Bool :=
  r.palette.all (isClosed r.m) && r.groups.all (fun g =>
    isClosed r.m g.numerator && isClosed r.m g.denominator) &&
  (List.range r.n).all (fun i => (List.range r.n).all (fun j =>
    marked special i j || r.old.any (avoids r i j)))

theorem coefficients {r : Model} {special : Option (Nat × Nat)} (ok : check r special=true) :
    (∀ v∈r.palette, Closed r.m v) ∧ (∀ g∈r.groups, Closed r.m g.numerator ∧ Closed r.m g.denominator) := by
  obtain ⟨h,_⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,groups⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · intro v hv
    exact closed_of_true (List.all_eq_true.mp p v hv)
  · intro g hg
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp groups g hg)
    exact ⟨closed_of_true u,closed_of_true v⟩

theorem select {r : Model} {special : Option (Nat × Nat)} (ok : check r special=true)
    {i j : Nat} (hi : i<r.n) (hj : j<r.n) (ordinary : marked special i j=false) :
    ∃ a b c, (a,b,c)∈r.old ∧ a<b ∧ b<c ∧ c<r.n ∧
      a≠i ∧ b≠i ∧ c≠i ∧ a≠j ∧ b≠j ∧ c≠j ∧ (frame r a b c).G≠zero := by
  have rows := (Bool.and_eq_true_iff.mp ok).2
  have row := List.all_eq_true.mp rows i (List.mem_range.mpr hi)
  have hit := List.all_eq_true.mp row j (List.mem_range.mpr hj)
  rw [ordinary] at hit
  obtain ⟨⟨a,b,c⟩,list,accepted⟩ := List.any_eq_true.mp hit
  exact ⟨a,b,c,list,of_decide_eq_true accepted⟩

end Erdos132.FieldSpoke.AnchorCover

#print axioms Erdos132.FieldSpoke.AnchorCover.closed_of_true
#print axioms Erdos132.FieldSpoke.AnchorCover.coefficients
#print axioms Erdos132.FieldSpoke.AnchorCover.select
