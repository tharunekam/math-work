import Init
import Init.Data.Nat.Bitwise.Lemmas

namespace MathFleet.W104.ReciprocityBits

/-- The two Lucas tests for reflected coefficients give different answers. -/
def asymmetric (i b : Nat) : Prop :=
  ¬ ((i &&& (2*b) = 0) ↔ (b &&& (2*i) = 0))

instance (i b : Nat) : Decidable (asymmetric i b) := by
  unfold asymmetric
  infer_instance

private theorem low_and (a b : Nat) (ha : a < 16) :
    a &&& b = a &&& (b%16) := by
  have h : (a &&& b)%16 = (a%16) &&& (b%16) :=
    Nat.and_mod_two_pow (a := a) (b := b) (n := 4)
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left ha),
      Nat.mod_eq_of_lt ha] at h
  exact h

private theorem asym_congr (i b c : Nat) (hi : i ≤ 5) (hc : b%16=c%16) :
    asymmetric i b ↔ asymmetric i c := by
  have hd : (2*b)%16 = (2*c)%16 := by omega
  have e₁ : i &&& (2*b) = i &&& (2*c) := calc
    _ = i &&& ((2*b)%16) := low_and _ _ (by omega)
    _ = i &&& ((2*c)%16) := by rw [hd]
    _ = _ := (low_and _ _ (by omega)).symm
  have e₂ : b &&& (2*i) = c &&& (2*i) := calc
    _ = (2*i) &&& (b%16) := by rw [Nat.and_comm]; exact low_and _ _ (by omega)
    _ = (2*i) &&& (c%16) := by rw [hc]
    _ = _ := by rw [Nat.and_comm c]; exact (low_and _ _ (by omega)).symm
  simp only [asymmetric,e₁,e₂]

private theorem smallTable : ∀ r : Fin 16, 3 ≤ r.val →
    ∃ i : Fin 6, i.val ≤ r.val ∧ asymmetric i.val (r.val-i.val) := by decide
private theorem modTable : ∀ r : Fin 16,
    ∃ i : Fin 6, asymmetric i.val (16+r.val-i.val) := by decide

/-- For every degree parameter n≥3, a witness i≤5 separates a coefficient
from its reflection in P_(2n+1). The only arithmetic input is binary AND. -/
theorem reflected_lucas_mismatch (n : Nat) (hn : 3 ≤ n) :
    ∃ i : Nat, i ≤ 5 ∧ i ≤ n ∧ asymmetric i (n-i) := by
  by_cases h : n < 16
  · obtain ⟨i,hi,ha⟩ := smallTable ⟨n,h⟩ hn
    exact ⟨i.val,by have := i.isLt; omega,hi,ha⟩
  · let r : Fin 16 := ⟨n%16,Nat.mod_lt _ (by decide)⟩
    obtain ⟨i,ha⟩ := modTable r
    have hi : i.val ≤ 5 := by have := i.isLt; omega
    have hc : (n-i.val)%16 = (16+r.val-i.val)%16 := by
      change (n-i.val)%16 = (16+(n%16)-i.val)%16
      omega
    exact ⟨i.val,hi,by omega,(asym_congr _ _ _ hi hc).mpr ha⟩

end MathFleet.W104.ReciprocityBits
#print axioms MathFleet.W104.ReciprocityBits.reflected_lucas_mismatch
