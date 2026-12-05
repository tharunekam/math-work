import Mathlib

/-! In a finite set of natural numbers, every strictly increasing supplier chain ends
at one of its prescribed seeds. The public theorems are `SeedForestColor.exists_color`
and `SeedForestColor.color_unique_on`. -/

namespace SeedForestColor

/-- A supplier returns its seed's label at a root and the next mark at an internal node. -/
def IsColoring (P : Finset ℕ) (supplier : ℕ → Bool ⊕ ℕ) (color : ℕ → Bool) : Prop :=
  (∀ q ∈ P, ∀ b, supplier q = Sum.inl b → color q = b) ∧
  (∀ q ∈ P, ∀ p, supplier q = Sum.inr p → color q = color p)

private def walk (supplier : ℕ → Bool ⊕ ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, q =>
    match supplier q with
    | .inl b => b
    | .inr p => walk supplier fuel p

private theorem walk_root (supplier : ℕ → Bool ⊕ ℕ) (fuel q : ℕ) (b : Bool)
    (hs : supplier q = Sum.inl b) : walk supplier (fuel + 1) q = b := by
  simp [walk, hs]

private theorem walk_edge (supplier : ℕ → Bool ⊕ ℕ) (fuel q p : ℕ)
    (hs : supplier q = Sum.inr p) : walk supplier (fuel + 1) q = walk supplier fuel p := by
  simp [walk, hs]

variable {P : Finset ℕ} {M : ℕ} {supplier : ℕ → Bool ⊕ ℕ}

private theorem walk_stable (bound : ∀ q ∈ P, q ≤ M)
    (step : ∀ q ∈ P, ∀ p, supplier q = Sum.inr p → p ∈ P ∧ q < p)
    (fuel : ℕ) :
    ∀ q ∈ P, M < q + fuel → walk supplier (fuel + 1) q = walk supplier fuel q := by
  induction fuel with
  | zero =>
    intro q hq h
    have hqM := bound q hq
    omega
  | succ k ih =>
    intro q hq h
    cases hs : supplier q with
    | inl b =>
      exact (walk_root supplier (k + 1) q b hs).trans (walk_root supplier k q b hs).symm
    | inr p =>
      obtain ⟨hp, hqp⟩ := step q hq p hs
      exact (walk_edge supplier (k + 1) q p hs).trans
        ((ih p hp (by omega)).trans (walk_edge supplier k q p hs).symm)

/-- Read at most `M + 1` suppliers to color all marks, allowing either label at a root. -/
theorem exists_color (bound : ∀ q ∈ P, q ≤ M)
    (step : ∀ q ∈ P, ∀ p, supplier q = Sum.inr p → p ∈ P ∧ q < p) :
    ∃ color : ℕ → Bool, IsColoring P supplier color := by
  refine ⟨walk supplier (M + 1), ?_, ?_⟩
  · intro q _ b hs
    exact walk_root supplier M q b hs
  · intro q hq p hs
    obtain ⟨hp, hqp⟩ := step q hq p hs
    exact (walk_edge supplier M q p hs).trans
      (walk_stable bound step M p hp (by omega)).symm

/-- Every coloring compatible with the suppliers agrees on the marked set. -/
theorem color_unique_on (bound : ∀ q ∈ P, q ≤ M)
    (step : ∀ q ∈ P, ∀ p, supplier q = Sum.inr p → p ∈ P ∧ q < p)
    {c d : ℕ → Bool} (hc : IsColoring P supplier c) (hd : IsColoring P supplier d) :
    ∀ q ∈ P, c q = d q := by
  have agree (fuel : ℕ) : ∀ q ∈ P, M < q + fuel → c q = d q := by
    induction fuel with
    | zero =>
      intro q hq h
      have hqM := bound q hq
      omega
    | succ k ih =>
      intro q hq h
      cases hs : supplier q with
      | inl b => exact (hc.1 q hq b hs).trans (hd.1 q hq b hs).symm
      | inr p =>
        obtain ⟨hp, hqp⟩ := step q hq p hs
        exact (hc.2 q hq p hs).trans ((ih p hp (by omega)).trans (hd.2 q hq p hs).symm)
  exact fun q hq => agree (M + 1) q hq (by omega)

end SeedForestColor
