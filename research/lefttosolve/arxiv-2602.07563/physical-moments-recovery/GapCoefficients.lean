import Init

namespace W24.OrderedGaps

/-- Reading a mask in increasing order of edge costs lists the chosen edges. -/
def selected : List Bool → Nat
  | [] => 0
  | false :: xs => selected xs
  | true :: xs => selected xs + 1

theorem selected_append (xs ys : List Bool) : selected (xs++ys) = selected xs + selected ys := by
  induction xs with
  | nil => simp [selected]
  | cons b xs ih => cases b <;> simp only [List.cons_append, selected, ih] <;> ac_rfl

theorem selected_le_length (xs : List Bool) : selected xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons b xs ih =>
    cases b
    · exact Nat.le_trans ih (Nat.le_succ _)
    · exact Nat.succ_le_succ ih

/-- Gap number `j+1` occurs in every selected edge after the first `j` positions. -/
theorem gap_coefficient (mask : List Bool) (j : Nat) :
    selected mask - j ≤ selected (mask.drop j) := by
  have h := Nat.le_trans (selected_le_length (mask.take j)) (List.length_take_le j mask)
  have hsplit := selected_append (mask.take j) (mask.drop j)
  rw [List.take_append_drop] at hsplit
  calc
    _ ≤ selected mask - selected (mask.take j) := Nat.sub_le_sub_left h _
    _ = _ := by rw [hsplit, Nat.add_sub_cancel_left]

def extra (mask : List Bool) (j : Nat) :=
  selected (mask.drop j) - (selected mask - j)

theorem exact_split (mask : List Bool) (j : Nat) :
    extra mask j + (selected mask-j) = selected (mask.drop j) :=
  Nat.sub_add_cancel (gap_coefficient mask j)

/-- Repeated addition supplies the integer multiples of real edge gaps.
The generic operations allow the same proof on any ordered additive target. -/
def copies {α : Type} (zero : α) (add : α → α → α) : Nat → α → α
  | 0, _ => zero
  | n+1, x => add (copies zero add n x) x

def scan {α : Type} (zero : α) (add : α → α → α) (w : Nat → Nat)
    (g : Nat → α) : Nat → α
  | 0 => zero
  | n+1 => add (scan zero add w g n) (copies zero add (w n) (g n))

theorem copies_mono {α : Type} (zero : α) (add : α → α → α) (le : α → α → Prop)
    (hz : le zero zero) (hadd : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d))
    {x y : α} (h : le x y) (n : Nat) :
    le (copies zero add n x) (copies zero add n y) := by
  induction n with
  | zero => exact hz
  | succ n ih => exact hadd ih h

theorem scan_mono {α : Type} (zero : α) (add : α → α → α) (le : α → α → Prop)
    (hz : le zero zero) (hadd : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d))
    (w : Nat → Nat) {g g' : Nat → α} (h : ∀ j, le (g j) (g' j)) (N : Nat) :
    le (scan zero add w g N) (scan zero add w g' N) := by
  induction N with
  | zero => exact hz
  | succ N ih => exact hadd ih (copies_mono zero add le hz hadd (h N) (w N))

/-- The ordinary probability proof conditions on the permutation. At fixed permutation,
each feasible mask supplies a residual form with the exact `extra` coefficients above.
Any two attained minima are ordered whenever their gap vectors are ordered. -/
theorem residual_min_mono {α ι : Type} (zero : α) (add : α → α → α) (le : α → α → Prop)
    (hz : le zero zero) (trans : ∀ {a b c}, le a b → le b c → le a c)
    (hadd : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d))
    (masks : ι → List Bool) {g g' : Nat → α} (h : ∀ j, le (g j) (g' j)) (N : Nat)
    (r r' : α) (hmin : ∀ i, le r (scan zero add (extra (masks i)) g N))
    (attained : ∃ i, scan zero add (extra (masks i)) g' N = r') : le r r' := by
  obtain ⟨i, rfl⟩ := attained
  exact trans (hmin i) (scan_mono zero add le hz hadd _ h N)

#print axioms gap_coefficient
#print axioms exact_split
#print axioms residual_min_mono
end W24.OrderedGaps
