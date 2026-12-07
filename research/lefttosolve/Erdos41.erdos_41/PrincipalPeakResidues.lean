module
prelude
public import ClampedCubicRun

@[expose] public section
namespace Erdos41.PrincipalPeakResidues
open Erdos41.ClampedCubicRun

/-- A residue subsequence of a doubled-cubic row cannot omit only a
sublinear number of ranks, assuming the indicated clamped energy shell. -/
theorem omissions (b : Nat → Nat) (m k : Nat)
    (shell : Shell b 2000 51 50 4096)
    (large : 8192000 ≤ m)
    (cap : ∀ j, j ≤ m → b j ≤ (j+k)^3) :
    m+k ≤ 18876*k+1874 := by
  obtain ⟨j,lo,hi,price⟩ := shell (m/2000) (by omega)
  have inside : j ≤ m := by omega
  have cut : j < 151*k := by
    cases Nat.lt_or_ge j (151*k) with
    | inl good => exact good
    | inr bad =>
      have excess := interval (fun _ => b j) (fun _ _ _ => Nat.le_refl _)
        51 50 151 j j (Nat.le_refl _) (by decide) price (by decide)
        (j+k) (by omega) (by omega)
      have upper := cap j inside
      omega
  omega

/-- Rank offset premise supplied by the 1,200-slot numerical certificate. -/
def ShiftedBudget (b : Nat → Nat) : Prop :=
  ∀ d, 1048576 ≤ d → ∃ j, 0 < j ∧ j ≤ 1200*d ∧ (j+d)^3 < b j

/-- A residue with m occupants whose original ranks skip k sites
must miss more than one site per 1,201 original ranks. -/
theorem shifted_omissions (b : Nat → Nat) (m k : Nat)
    (shifted : ShiftedBudget b)
    (large : 1259339776 ≤ m+k)
    (cap : ∀ j, j ≤ m → b j ≤ (j+k)^3) :
    m+k < 1201*k := by
  cases Nat.lt_or_ge m 1258291200 with
  | inl small => omega
  | inr big =>
    let d := m/1200
    have start : 1048576 ≤ d := by dsimp [d]; omega
    obtain ⟨j,_,hi,price⟩ := shifted d start
    have inside : j ≤ m := by dsimp [d] at hi; omega
    have gap : d < k := by
      cases Nat.lt_or_ge d k with
      | inl h => exact h
      | inr h =>
        have bound := Nat.pow_le_pow_left (Nat.add_le_add_left h j) 3
        have row := cap j inside
        omega
    dsimp [d] at gap
    omega

end Erdos41.PrincipalPeakResidues

#print axioms Erdos41.PrincipalPeakResidues.omissions

#print axioms Erdos41.PrincipalPeakResidues.shifted_omissions
