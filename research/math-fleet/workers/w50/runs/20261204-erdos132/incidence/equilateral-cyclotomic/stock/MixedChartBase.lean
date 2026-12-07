import Init

namespace Erdos132.MixedChart

abbrev Matrix := List (List Nat)

def color (m : Matrix) (i j : Nat) : Nat :=
  (m.getD (max i j) []).getD (min i j) 0

def palette (m : Matrix) : List Nat → List Nat
  | [] => []
  | i::is => (is.map (color m i)) ++ palette m is

def rare (m : Matrix) (c : List Nat) : Nat :=
  let vals := palette m c
  (vals.eraseDups.filter fun x => decide (vals.count x ≤ c.length)).length

def accept (m : Matrix) (c : List Nat) : Bool :=
  decide (c.length < 5 ∨ 2 ≤ rare m c)

def check (m : Matrix) (c : List Nat) : List Nat → Bool
  | [] => accept m c
  | i::is => check m c is &&
      (if c.all (fun j => decide (0 < color m i j)) then check m (i::c) is else true)

/-- A choice of a subclique extending the compulsory sites, in the
order supplied by the finite phase matrix. -/
inductive Select (m : Matrix) : List Nat → List Nat → List Nat → Prop
  | done (c : List Nat) : Select m c [] c
  | skip {c is f : List Nat} (i : Nat) : Select m c is f → Select m c (i::is) f
  | take {c is f : List Nat} (i : Nat) :
      c.all (fun j => decide (0 < color m i j)) = true →
      Select m (i::c) is f → Select m c (i::is) f

theorem sound {m : Matrix} {c is f : List Nat} (pick : Select m c is f)
    (pass : check m c is=true) : f.length < 5 ∨ 2 ≤ rare m f := by
  revert pass
  induction pick with
  | done c =>
    intro pass
    simpa [check,accept] using pass
  | skip i w ih =>
    intro pass
    simp only [check, Bool.and_eq_true] at pass
    exact ih pass.1
  | take i compatible w ih =>
    intro pass
    simp [check, compatible] at pass
    exact ih pass.2

def verify (b : Nat × Matrix) : Bool :=
  check b.2 (List.range b.1) ((List.range b.2.length).drop b.1)

theorem checked {base : Nat} {m : Matrix} (pass : verify (base,m)=true)
    {f : List Nat} (pick : Select m (List.range base) ((List.range m.length).drop base) f) :
    f.length<5 ∨ 2≤rare m f :=
  sound pick pass

end Erdos132.MixedChart
#print axioms Erdos132.MixedChart.sound
#print axioms Erdos132.MixedChart.checked
