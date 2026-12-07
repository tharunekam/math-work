module
prelude
import Init.ByCases
public import Init.Data.Nat.Lemmas
public import Init.Data.List.Basic
@[expose] public section

namespace A154258.PairedCharges

/-- The larger of the charges, with the right entry used on a tie. -/
def larger (a b : Nat) := if a ≤ b then b else a

private theorem larger_le (a b t : Nat) : larger a b ≤ t ↔ a ≤ t ∧ b ≤ t := by
  by_cases h : a ≤ b
  · simp only [larger, if_pos h]
    exact ⟨fun hb => ⟨Nat.le_trans h hb, hb⟩, And.right⟩
  · have hba : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge h)
    simp only [larger, if_neg h]
    exact ⟨fun ha => ⟨ha, Nat.le_trans hba ha⟩, And.left⟩

/-- Number of entries at or below a fixed charge; repeated entries retain multiplicity. -/
def atMost (t : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x ≤ t then 1 else 0) + atMost t xs

private theorem translatedMax (a t : Nat) (ys : List Nat) :
    atMost t (ys.map (fun b => larger a b)) = if a ≤ t then atMost t ys else 0 := by
  induction ys with
  | nil => simp [atMost]
  | cons y ys ih =>
    by_cases ha : a ≤ t <;> by_cases hy : y ≤ t <;>
      simp [atMost, ih, larger_le, ha, hy]

/-- Number of ordered independent choices for which the larger charge is at most t. -/
def jointlyAtMost (t : Nat) (ys : List Nat) : List Nat → Nat
  | [] => 0
  | a :: xs => atMost t (ys.map (fun b => larger a b)) + jointlyAtMost t ys xs

/-- The cumulative histogram of the combined provider is the product of its two
marginal cumulative histograms, with arbitrary multiplicity and including ties. -/
theorem joint_count (xs ys : List Nat) (t : Nat) :
    jointlyAtMost t ys xs = atMost t xs * atMost t ys := by
  induction xs with
  | nil => simp [jointlyAtMost, atMost]
  | cons x xs ih =>
    by_cases h : x ≤ t <;>
      simp [jointlyAtMost, atMost, translatedMax, h, ih, Nat.add_mul]

/-- Any decreasing certification test on one possible distinguished slot succeeds
with the larger charge exactly when both permitted individual choices succeed. -/
theorem certified_max_iff (safe : Nat → Prop)
    (down : ∀ {x y}, x ≤ y → safe y → safe x) (a b : Nat) :
    safe (larger a b) ↔ safe a ∧ safe b := by
  by_cases hab : a ≤ b
  · simp only [larger, if_pos hab]
    exact ⟨fun h => ⟨down hab h,h⟩, And.right⟩
  · have hba : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge hab)
    simp only [larger, if_neg hab]
    exact ⟨fun h => ⟨h,down hba h⟩, And.left⟩

#print axioms joint_count
#print axioms certified_max_iff

end A154258.PairedCharges
