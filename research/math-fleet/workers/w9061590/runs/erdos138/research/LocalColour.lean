import Mathlib

namespace OMA.E138Counting

/-- The registered balanced function, represented on the cyclic group for the Fourier estimate. -/
noncomputable def localField (P M : ℕ) (χ : ℕ → Fin 2) (δ : ℝ) (x : ZMod (P+1)) : ℝ :=
  if 1 ≤ x.val ∧ x.val ≤ M then (if χ x.val = 0 then 1 else 0) - δ else 0

theorem extended_red_bounds (P M : ℕ) (χ : ℕ → Fin 2) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (x : ZMod (P+1)) :
    0 ≤ δ + localField P M χ δ x ∧ δ + localField P M χ δ x ≤ 1 := by
  unfold localField
  split_ifs <;> constructor <;> linarith

theorem extended_red_at_nat {P M t : ℕ} (hM : M < P+1) (ht : 1 ≤ t) (ht' : t ≤ M)
    (χ : ℕ → Fin 2) (δ : ℝ) :
    δ + localField P M χ δ (t : ZMod (P+1)) = if χ t = 0 then 1 else 0 := by
  unfold localField
  rw [ZMod.val_natCast_of_lt (ht'.trans_lt hM), if_pos ⟨ht, ht'⟩]
  ring

end OMA.E138Counting
